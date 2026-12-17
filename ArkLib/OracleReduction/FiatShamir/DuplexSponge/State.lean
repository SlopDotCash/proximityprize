/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.Hash.DomainSep
import ArkLib.Data.Hash.Keccak

open LegacyDuplex

/-!
# Stateful Verifier and Prover Implementations for Duplex-Sponge Fiat-Shamir

This module provides the concrete implementations of the state structures used by the prover and
verifier when executing a Duplex-Sponge Fiat-Shamir (DSFS) protocol. The design matches the
stateful abstractions of the `spongefish` Rust implementation, bridging the gap between stateful
systems programming and the clean, functional oracle reductions of our core protocol logic.

## State Abstractions

- `HashStateWithInstructions`: Tracks the sequence of sponge operations
  (absorbing/squeezing/ratcheting) against a FIFO queue of expected domain-separated operations,
  preventing out-of-order execution.
- `FSVerifierState`: Represents the verifier's operational state, combining the stateful hash
  context with a read-only transcript segment (NARG string).
- `FSProverState`: Extends the verifier state with the prover's private random number generator,
  reconstructed to derive randomness deterministically bound to the transcript.
-/

instance : Repr ByteArray where
  reprPrec b n := List.repr b.toList n

/-- A stateful hash object that interfaces with duplex sponges.

Rust interface:
```rust
#[derive(Clone)]
pub struct HashStateWithInstructions<H, U = u8>
where
    U: Unit,
    H: DuplexSpongeInterface<U>,
{
    /// The internal duplex sponge used for absorbing and squeezing data.
    ds: H,
    /// A stack of expected sponge operations.
    stack: VecDeque<Op>,
    /// Marker to associate the unit type `U` without storing a value.
    _unit: PhantomData<U>,
}
```

This structure maintains the sponge state and tracks expected operations to ensure
protocol compliance.
-/
structure HashStateWithInstructions (U : Type) [SpongeUnit U] (H : Type*)
    [DuplexSpongeInterface U H] where
  /-- The internal duplex sponge used for absorbing and squeezing data. -/
  ds : H
  /-- A stack of expected sponge operations (FIFO queue). -/
  stack : Array DomainSeparator.Op
deriving Inhabited, DecidableEq, Repr

namespace HashStateWithInstructions

variable {U : Type} {H : Type*} [SpongeUnit U] [DuplexSpongeInterface U H]

/-- Generate a 32-byte tag from the domain separator bytes using Keccak.

Rust implementation:
```rust
fn generate_tag(iop_bytes: &[u8]) -> [u8; 32] {
    let mut keccak = Keccak::default();
    keccak.absorb_unchecked(iop_bytes);
    let mut tag = [0u8; 32];
    keccak.squeeze_unchecked(&mut tag);
    tag
}
```
-/
def generateTag (iopBytes : ByteArray) : Vector UInt8 32 :=
  -- spongefish's `generate_tag` constructs a fresh `tiny_keccak` `Keccak` (the *original*
  -- Keccak with rate 1088 / capacity 512 / `0x01` padding — i.e. Ethereum's keccak256, NOT
  -- NIST SHA3-256), absorbs `iop_bytes`, then squeezes 32 bytes. That is exactly
  -- `keccak256 iopBytes`, returned as a fixed-length 32-byte vector.
  Keccak.keccak256Vector iopBytes

/-- The generated domain-separator tag is always a 32-byte Keccak digest. -/
@[simp] theorem generateTag_toList_length (iopBytes : ByteArray) :
    (generateTag iopBytes).toList.length = 32 := by
  simp [generateTag]

/-- Initialize a stateful hash object from a domain separator.

Rust interface:
```rust
pub fn new(domain_separator: &DomainSeparator<H, U>) -> Self
```
-/
def new (domainSeparator : DomainSeparator U H) : HashStateWithInstructions U H :=
  letI stack := domainSeparator.finalize
  letI tag := generateTag domainSeparator.asBytes
  { ds := Initialize.new tag, stack := stack }

/-- The sponge of a freshly initialized hash state is initialized from the Keccak tag of the domain
separator bytes (so the tag is not discarded by the wrapper). -/
theorem new_ds (domainSeparator : DomainSeparator U H) :
    (new domainSeparator).ds = Initialize.new (generateTag domainSeparator.asBytes) := rfl

/-- A freshly initialized hash state expects exactly the finalized operation schedule. -/
theorem new_stack (domainSeparator : DomainSeparator U H) :
    (new domainSeparator).stack = domainSeparator.finalize := rfl

/-- Perform secure absorption of elements into the sponge.

Rust interface:
```rust
pub fn absorb(&mut self, input: &[U]) -> Result<(), DomainSeparatorMismatch>
```
-/
def absorb (state : HashStateWithInstructions U H) (input : Array U) :
    Except DomainSeparatorMismatch (HashStateWithInstructions U H) :=
  -- The next expected operation (front of the FIFO stack) must be an `Absorb count`, and the
  -- requested number of units `input.size` must not exceed the remaining `count`. We then absorb
  -- the units into the underlying duplex sponge and update the front op accordingly: if all of the
  -- expected count is consumed we pop the op, otherwise we decrement its count.
  -- Mirrors `spongefish`'s `HashStateWithInstructions::absorb`.
  match state.stack[0]? with
  | some (DomainSeparator.Op.Absorb count) =>
    if input.size ≤ count then
      let newDs := DuplexSpongeInterface.absorbUnchecked (state.ds, input)
      let newStack :=
        if input.size = count then
          state.stack.extract 1
        else
          state.stack.set! 0 (DomainSeparator.Op.Absorb (count - input.size))
      .ok { ds := newDs, stack := newStack }
    else
      .error { message :=
        s!"Not enough absorb operations: expected at most {count}, got {input.size}" }
  | _ =>
    .error { message := "Invalid tag: expected an Absorb operation" }

/-- If the next expected operation exactly matches the input length, `absorb` consumes it. -/
theorem absorb_eq_ok_of_next_absorb_eq_size
    (state : HashStateWithInstructions U H) (input : Array U)
    (hnext : state.stack[0]? = some (DomainSeparator.Op.Absorb input.size)) :
    state.absorb input =
      .ok { ds := DuplexSpongeInterface.absorbUnchecked (state.ds, input),
            stack := state.stack.extract 1 } := by
  simp [absorb, hnext]

/-- Perform a secure squeeze operation.

Rust interface:
```rust
pub fn squeeze(&mut self, output: &mut [U]) -> Result<(), DomainSeparatorMismatch>
```
-/
def squeeze (state : HashStateWithInstructions U H) (outputSize : Nat) :
    Except DomainSeparatorMismatch (HashStateWithInstructions U H × Array U) :=
  -- The next expected operation (front of the FIFO stack) must be a `Squeeze count`, and the
  -- requested number of output units `outputSize` must not exceed the remaining `count`. We squeeze
  -- the units out of the underlying duplex sponge (squeezing into a zero-initialized buffer of the
  -- requested size) and update the front op accordingly: if all of the expected count is consumed
  -- we pop the op, otherwise we decrement its count.
  -- Mirrors `spongefish`'s `HashStateWithInstructions::squeeze`.
  match state.stack[0]? with
  | some (DomainSeparator.Op.Squeeze count) =>
    if outputSize ≤ count then
      let (newDs, output) :=
        DuplexSpongeInterface.squeezeUnchecked (state.ds, (Array.replicate outputSize (0 : U)))
      let newStack :=
        if outputSize = count then
          state.stack.extract 1
        else
          state.stack.set! 0 (DomainSeparator.Op.Squeeze (count - outputSize))
      .ok ({ ds := newDs, stack := newStack }, output)
    else
      .error { message :=
        s!"Not enough squeeze operations: expected at most {count}, got {outputSize}" }
  | _ =>
    .error { message := "Invalid tag: expected a Squeeze operation" }

/-- If the next expected operation exactly matches the requested output size, `squeeze` consumes
it. -/
theorem squeeze_eq_ok_of_next_squeeze_eq_size
    (state : HashStateWithInstructions U H) (outputSize : Nat)
    (hnext : state.stack[0]? = some (DomainSeparator.Op.Squeeze outputSize)) :
    state.squeeze outputSize =
      let result := DuplexSpongeInterface.squeezeUnchecked
        (state.ds, Array.replicate outputSize (0 : U))
      .ok ({ ds := result.1, stack := state.stack.extract 1 }, result.2) := by
  simp [squeeze, hnext]

/-- Process a hint operation.

Rust interface:
```rust
pub fn hint(&mut self) -> Result<(), DomainSeparatorMismatch>
```
-/
def hint (state : HashStateWithInstructions U H) :
    Except DomainSeparatorMismatch (HashStateWithInstructions U H) :=
  -- The next expected operation (front of the FIFO stack) must be a `Hint`.
  -- A hint is processed out-of-band, so it does not touch the underlying sponge; we simply
  -- pop the `Hint` op off the stack. Mirrors `spongefish`'s `HashStateWithInstructions::hint`.
  match state.stack[0]? with
  | some DomainSeparator.Op.Hint =>
    .ok { state with stack := state.stack.extract 1 }
  | _ =>
    .error { message := "Invalid tag: expected a Hint operation" }

/-- If the next expected operation is `Hint`, `hint` consumes exactly that operation. -/
theorem hint_eq_ok_of_next_hint
    (state : HashStateWithInstructions U H)
    (hnext : state.stack[0]? = some DomainSeparator.Op.Hint) :
    state.hint = .ok { state with stack := state.stack.extract 1 } := by
  simp [hint, hnext]

/-- Perform a ratchet operation.

Rust interface:
```rust
pub fn ratchet(&mut self) -> Result<(), DomainSeparatorMismatch>
```
-/
def ratchet (state : HashStateWithInstructions U H) :
    Except DomainSeparatorMismatch (HashStateWithInstructions U H) :=
  -- The next expected operation (front of the FIFO stack) must be a `Ratchet`.
  -- We pop it off the stack and ratchet the underlying duplex sponge.
  -- Mirrors `spongefish`'s `HashStateWithInstructions::ratchet`.
  match state.stack[0]? with
  | some DomainSeparator.Op.Ratchet =>
    .ok { ds := DuplexSpongeInterface.ratchetUnchecked (U := U) state.ds,
          stack := state.stack.extract 1 }
  | _ =>
    .error { message := "Invalid tag: expected a Ratchet operation" }

/-- If the next expected operation is `Ratchet`, `ratchet` consumes it and ratchets the sponge. -/
theorem ratchet_eq_ok_of_next_ratchet
    (state : HashStateWithInstructions U H)
    (hnext : state.stack[0]? = some DomainSeparator.Op.Ratchet) :
    state.ratchet =
      .ok { ds := DuplexSpongeInterface.ratchetUnchecked (U := U) state.ds,
            stack := state.stack.extract 1 } := by
  simp [ratchet, hnext]

end HashStateWithInstructions

/-- The verifier state for interactive proofs.

Rust interface:
```rust
pub struct VerifierState<'a, H = DefaultHash, U = u8>
where
    H: DuplexSpongeInterface<U>,
    U: Unit,
{
    pub(crate) hash_state: HashStateWithInstructions<H, U>,
    pub(crate) narg_string: &'a [u8],
}
```

The verifier state contains a hash state and a reference to the NARG string
(Non-interactive ARGument string) containing the proof transcript.
-/
structure FSVerifierState (U : Type) [SpongeUnit U] (H : Type*) [DuplexSpongeInterface U H] where
  /-- The hash state tracking expected operations. -/
  hashState : HashStateWithInstructions U H
  /-- The NARG string containing the proof transcript. -/
  nargString : ByteArray
deriving Repr

namespace FSVerifierState

variable {U : Type} {H : Type*} [SpongeUnit U] [DuplexSpongeInterface U H]

/-- Create a new VerifierState from a domain separator and NARG string.

Rust interface:
```rust
pub fn new(domain_separator: &DomainSeparator<H, U>, narg_string: &'a [u8]) -> Self
```
-/
def new (domainSeparator : DomainSeparator U H) (nargString : ByteArray) :
    FSVerifierState U H :=
  { hashState := HashStateWithInstructions.new domainSeparator,
    nargString := nargString }

/-- Read units from the NARG string and absorb them.

Rust interface:
```rust
pub fn fill_next_units(&mut self, input: &mut [U]) -> Result<(), DomainSeparatorMismatch>
```
-/
def fillNextUnits (state : FSVerifierState U H) (count : Nat) :
    Except DomainSeparatorMismatch (FSVerifierState U H × Array U) := do
  -- Check if we have enough bytes in the NARG string
  let bytesNeeded := count * HasSize.size U UInt8
  if state.nargString.size < bytesNeeded then
    .error {
      message := s!"Insufficient transcript remaining, need {bytesNeeded} bytes,
        got {state.nargString.size}" }
  else
    -- Read the required bytes
    let readBytes := state.nargString.extract 0 bytesNeeded
    let remaining := state.nargString.extract bytesNeeded state.nargString.size
    -- Deserialize units from bytes: unit `i` occupies the half-open byte range
    -- `[i * size, (i + 1) * size)` (`ByteArray.extract` takes a start and an *end* offset).
    let units := Array.range count |>.mapM (fun i =>
      let unitBytes :=
        readBytes.extract (i * HasSize.size U UInt8) ((i + 1) * HasSize.size U UInt8)
      DeserializeOption.deserialize unitBytes)
    match units with
    | some unitsArray =>
      -- Absorb into hash state
      let newHashState ← state.hashState.absorb unitsArray
      .ok ({ hashState := newHashState, nargString := remaining }, unitsArray)
    | none =>
      .error { message := "Failed to deserialize units from NARG string" }

/-- Read a hint from the NARG string.

Rust interface:
```rust
pub fn hint_bytes(&mut self) -> Result<&'a [u8], DomainSeparatorMismatch>
```
-/
def hintBytes (state : FSVerifierState U H) :
    Except DomainSeparatorMismatch (FSVerifierState U H × ByteArray) := do
  let newHashState ← state.hashState.hint
  -- Ensure at least 4 bytes are available for the length prefix
  if state.nargString.size < 4 then
    .error { message := "Insufficient transcript remaining for hint" }
  else
    -- Read 4-byte little-endian length prefix explicitly
    let byte0 := state.nargString[0]!.toNat
    let byte1 := state.nargString[1]!.toNat
    let byte2 := state.nargString[2]!.toNat
    let byte3 := state.nargString[3]!.toNat
    let length := byte0 + (byte1 <<< 8) + (byte2 <<< 16) + (byte3 <<< 24)
    let rest := state.nargString.extract 4 state.nargString.size
    -- Ensure the rest of the slice has `length` bytes
    if rest.size < length then
      .error { message := s!"Insufficient transcript remaining, got {rest.size}, need {length}" }
    else
      -- Split the hint and advance the transcript
      let hint := rest.extract 0 length
      let remaining := rest.extract length rest.size
      .ok ({ hashState := newHashState, nargString := remaining }, hint)

/-- Signal the end of statement with ratcheting.

Rust interface:
```rust
pub fn ratchet(&mut self) -> Result<(), DomainSeparatorMismatch>
```
-/
def ratchet (state : FSVerifierState U H) :
    Except DomainSeparatorMismatch (FSVerifierState U H) := do
  let newHashState ← state.hashState.ratchet
  .ok { hashState := newHashState, nargString := state.nargString }

end FSVerifierState

/-- A cryptographically-secure random number generator bound to the protocol transcript.

Rust interface:
```rust
pub struct ProverPrivateRng<R: RngCore + CryptoRng> {
    /// The duplex sponge that is used to generate the random coins.
    pub(crate) ds: Keccak,
    /// The cryptographic random number generator that seeds the sponge.
    pub(crate) csrng: R,
}
```

This ensures that the prover's randomness is deterministically derived from the protocol
transcript while being seeded by a cryptographically secure source.
-/
structure ProverPrivateRng (R : Type*) where
  /-- The duplex sponge for generating random coins. -/
  ds : Unit -- Note: Replace with actual Keccak type
  /-- The cryptographic random number generator -/
  csrng : R
deriving Repr

/-- The prover state for interactive proofs.

Rust interface:
```rust
pub struct ProverState<H = DefaultHash, U = u8, R = DefaultRng>
where
    U: Unit,
    H: DuplexSpongeInterface<U>,
    R: RngCore + CryptoRng,
{
    /// The randomness state of the prover.
    pub(crate) rng: ProverPrivateRng<R>,
    /// The public coins for the protocol
    pub(crate) hash_state: HashStateWithInstructions<H, U>,
    /// The encoded data.
    pub(crate) narg_string: Vec<u8>,
}
```

The Fiat-Shamir prover state maintains secret randomness, tracks the protocol state, and builds
the proof transcript. This extends the verifier state to include the randomness state.
-/
structure FSProverState (U : Type) [SpongeUnit U] (H : Type*) [DuplexSpongeInterface U H]
    (R : Type*) extends FSVerifierState U H where
  /-- The randomness state of the prover. -/
  rng : ProverPrivateRng R
deriving Repr

namespace FSProverState

variable {U : Type} {H : Type*} {R : Type*} [SpongeUnit U] [DuplexSpongeInterface U H]

/-- Create a new `FSProverState` from a domain separator and RNG.

Rust interface:
```rust
pub fn new(domain_separator: &DomainSeparator<H, U>, csrng: R) -> Self
```
-/
def new (domainSeparator : DomainSeparator U H) (csrng : R) : FSProverState U H R :=
  let hashState := HashStateWithInstructions.new domainSeparator
  -- The private randomness state is initialized and bound to the protocol context.
  let rng : ProverPrivateRng R := { ds := (), csrng := csrng }
  { rng := rng, hashState := hashState, nargString := ByteArray.empty }

/-- Add units to the protocol transcript.

Rust interface:
```rust
pub fn add_units(&mut self, input: &[U]) -> Result<(), DomainSeparatorMismatch>
```
-/
def addUnits (state : FSProverState U H R) (input : Array U) :
    Except DomainSeparatorMismatch (FSProverState U H R) :=
  match state.hashState.absorb input with
  | .ok newHashState =>
    -- Update the prover state and append the serialized units to the proof transcript
    -- (spongefish: `U::write(input, &mut self.narg_string)`).
    .ok { rng := state.rng, hashState := newHashState,
          nargString := input.foldl (fun acc u => acc ++ serialize u) state.nargString }
  | .error e => .error e

/-- Add a hint to the protocol transcript.

Rust interface:
```rust
pub fn hint_bytes(&mut self, hint: &[u8]) -> Result<(), DomainSeparatorMismatch>
```
-/
def hintBytes (state : FSProverState U H R) (hint : ByteArray) :
    Except DomainSeparatorMismatch (FSProverState U H R) :=
  match state.hashState.hint with
  | .ok newHashState =>
    -- Update the prover state and append the hint to the proof transcript, prefixed by its length
    -- as 4 little-endian bytes (the format read back by `FSVerifierState.hintBytes`).
    let len := hint.size
    let lenBytes := ByteArray.mk #[len.toUInt8, (len >>> 8).toUInt8, (len >>> 16).toUInt8,
      (len >>> 24).toUInt8]
    .ok { rng := state.rng, hashState := newHashState,
          nargString := state.nargString ++ lenBytes ++ hint }
  | .error e => .error e

/-- Ratchet the protocol state.

Rust interface:
```rust
pub fn ratchet(&mut self) -> Result<(), DomainSeparatorMismatch>
```
-/
def ratchet (state : FSProverState U H R) :
    Except DomainSeparatorMismatch (FSProverState U H R) :=
  match state.hashState.ratchet with
  | .ok newHashState =>
    .ok { rng := state.rng, hashState := newHashState, nargString := state.nargString }
  | .error e => .error e

/-- Get the current NARG string (proof transcript).

Rust interface:
```rust
pub fn narg_string(&self) -> &[u8]
```
-/
def getNargString (state : FSProverState U H R) : ByteArray := state.nargString

end FSProverState

/-- Type class for unit transcript operations.

Rust interface:
```rust
pub trait UnitTranscript<U> {
    fn public_units(&mut self, input: &[U]) -> Result<(), DomainSeparatorMismatch>;
    fn fill_challenge_units(&mut self, input: &mut [U]) -> Result<(), DomainSeparatorMismatch>;
}
```
-/
class UnitTranscript (α : Type*) (U : Type) where
  /-- Add public units without writing to transcript. -/
  publicUnits : α → Array U → Except DomainSeparatorMismatch α
  /-- Fill array with challenge units. -/
  fillChallengeUnits : α → Nat → Except DomainSeparatorMismatch (α × Array U)

/-- UnitTranscript instance for FSVerifierState. -/
instance {U : Type} {H : Type*} [SpongeUnit U] [DuplexSpongeInterface U H] :
    UnitTranscript (FSVerifierState U H) U where
  publicUnits state input := do
    let newHashState ← state.hashState.absorb input
    .ok { hashState := newHashState, nargString := state.nargString }
  fillChallengeUnits state count := do
    let (newHashState, output) ← state.hashState.squeeze count
    .ok ({ hashState := newHashState, nargString := state.nargString }, output)

/-- UnitTranscript instance for FSProverState. -/
instance {U : Type} {H : Type*} {R : Type*} [SpongeUnit U] [DuplexSpongeInterface U H] :
    UnitTranscript (FSProverState U H R) U where
  publicUnits state input := do
    -- Public units are absorbed but not added to transcript
    let newState ← state.addUnits input
    .ok { rng := newState.rng, hashState := newState.hashState,
          nargString := state.nargString } -- Keep old NARG string
  fillChallengeUnits state count :=
    match state.hashState.squeeze count with
    | .ok (newHashState, output) =>
      .ok ({ rng := state.rng, hashState := newHashState, nargString := state.nargString }, output)
    | .error e => .error e

namespace DomainSeparator

variable {H : Type*} {U : Type} {R : Type*} [SpongeUnit U] [DuplexSpongeInterface U H]

/-- Create a ProverState from this domain separator.

Rust interface:
```rust
pub fn to_prover_state(&self) -> crate::ProverState<H, U, crate::DefaultRng>
```
-/
def toProverState (ds : DomainSeparator U H) (rng : R) : FSProverState U H R :=
  FSProverState.new ds rng

/-- Create a FSVerifierState from this domain separator and transcript.

Rust interface:
```rust
pub fn to_verifier_state<'a>(&self, transcript: &'a [u8]) -> crate::VerifierState<'a, H, U>
```
-/
def toVerifierState (ds : DomainSeparator U H) (transcript : ByteArray) : FSVerifierState U H :=
  FSVerifierState.new ds transcript

end DomainSeparator

/-! ## Initialization and transcript-parsing regressions -/

namespace HashStateWithInstructions

open CanonicalSpongeState in
/-- For the canonical byte-unit duplex sponge with capacity at least `32`, the hash state's sponge
is a function of the domain separator's Keccak tag that does **not** discard it: two domain
separators whose tags differ get different initial sponges, even if their operation schedules
(`finalize`) coincide. -/
theorem new_ds_ne_of_generateTag_ne [SpongeSize] [Permute (CanonicalSpongeState UInt8)]
    (hC : 32 ≤ SpongeSize.C)
    (d₁ d₂ : DomainSeparator UInt8 (CanonicalDuplexSponge UInt8))
    (htag : generateTag d₁.asBytes ≠ generateTag d₂.asBytes) :
    (new d₁).ds ≠ (new d₂).ds := by
  intro h
  apply htag
  have hstate := congrArg DuplexSponge.state h
  simp only [new_ds, DuplexSponge.new_state, new_eq_ivToState] at hstate
  exact ivToState_injective_uint8 hC hstate

end HashStateWithInstructions

namespace FSStateRegression

/-- A trivial sponge recording the absorbed units, used only to exercise transcript parsing. -/
structure LogSponge (U : Type) where
  log : Array U
deriving Inhabited, DecidableEq, Repr

instance {U : Type} [SpongeUnit U] : DuplexSpongeInterface U (LogSponge U) where
  default := ⟨#[]⟩
  zero := ⟨#[]⟩
  new _ := ⟨#[]⟩
  absorbUnchecked := fun (s, arr) => ⟨s.log ++ arr⟩
  squeezeUnchecked := fun (s, arr) => (s, arr)
  ratchetUnchecked := id

/-- A two-byte sponge unit (little-endian pair of bytes), to exercise units wider than a byte. -/
structure Unit16 where
  lo : UInt8
  hi : UInt8
deriving DecidableEq, Repr

instance : Zero Unit16 := ⟨⟨0, 0⟩⟩

instance : Serialize Unit16 ByteArray where
  serialize u := ByteArray.mk #[u.lo, u.hi]

instance : DeserializeOption Unit16 ByteArray where
  deserialize bytes := if h : bytes.size = 2 then some ⟨bytes[0], bytes[1]⟩ else none

instance : Serde Unit16 ByteArray where

instance : HasSize Unit16 UInt8 where
  size := 2
  toFun := ⟨fun u => #v[u.lo, u.hi], by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h0 := congrArg (·[0]) h
    have h1 := congrArg (·[1]) h
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ] at h0 h1
    simp [h0, h1]⟩

instance : SpongeUnit Unit16 where

/-- A verifier state expecting one `Absorb count` operation and reading the given bytes. -/
def verifierState (U : Type) [SpongeUnit U] (count : Nat) (bytes : ByteArray) :
    FSVerifierState U (LogSponge U) :=
  { hashState := { ds := default, stack := #[DomainSeparator.Op.Absorb count] },
    nargString := bytes }

/-- A prover state expecting one `Absorb count` operation, with an empty transcript. -/
def proverState (U : Type) [SpongeUnit U] (count : Nat) : FSProverState U (LogSponge U) Unit :=
  { hashState := { ds := default, stack := #[DomainSeparator.Op.Absorb count] },
    nargString := ByteArray.empty, rng := { ds := (), csrng := () } }

/-- The units read by `fillNextUnits`, or `none` on error. -/
def readUnits {U : Type} [SpongeUnit U] (st : FSVerifierState U (LogSponge U)) (count : Nat) :
    Option (Array U) :=
  match st.fillNextUnits count with
  | .ok (_, units) => some units
  | .error _ => none

/-- The transcript bytes produced by the prover after `addUnits`, or `none` on error. -/
def written {U : Type} [SpongeUnit U] (st : FSProverState U (LogSponge U) Unit)
    (input : Array U) : Option (List UInt8) :=
  match st.addUnits input with
  | .ok st' => some st'.nargString.toList
  | .error _ => none

/-- Prover/verifier round trip: the units the prover writes are the units the verifier reads. -/
def roundTrip {U : Type} [SpongeUnit U] (input : Array U) : Option (Array U) :=
  match (proverState U input.size).addUnits input with
  | .ok st' => readUnits (verifierState U input.size st'.nargString) input.size
  | .error _ => none

/-- Two byte units are both read (previously the second unit was parsed from an empty slice). -/
example : readUnits (verifierState UInt8 2 (ByteArray.mk #[10, 20])) 2 = some #[10, 20] := by
  decide +kernel

/-- Units wider than one byte are read from consecutive two-byte windows. -/
example : readUnits (verifierState Unit16 2 (ByteArray.mk #[1, 2, 3, 4])) 2 =
    some #[⟨1, 2⟩, ⟨3, 4⟩] := by
  decide +kernel

/-- A truncated transcript is rejected. -/
example : readUnits (verifierState Unit16 2 (ByteArray.mk #[1, 2, 3])) 2 = none := by
  decide +kernel

/-- The prover writes the serialized units into the transcript. -/
example : written (proverState Unit16 2) #[⟨1, 2⟩, ⟨3, 4⟩] = some [1, 2, 3, 4] := by
  decide +kernel

/-- Multi-unit prover/verifier round trips, for byte units and two-byte units. -/
example : roundTrip (#[7, 8, 9] : Array UInt8) = some #[7, 8, 9] := by
  decide +kernel

example : roundTrip (#[⟨1, 2⟩, ⟨3, 4⟩, ⟨5, 6⟩] : Array Unit16) = some #[⟨1, 2⟩, ⟨3, 4⟩, ⟨5, 6⟩] := by
  decide +kernel

/-- Hint round trip: the verifier reads back exactly the hint bytes the prover wrote. -/
def hintRoundTrip (hint : ByteArray) : Option (List UInt8) :=
  let hs : HashStateWithInstructions UInt8 (LogSponge UInt8) :=
    { ds := default, stack := #[DomainSeparator.Op.Hint] }
  let st : FSProverState UInt8 (LogSponge UInt8) Unit :=
    { hashState := hs, nargString := ByteArray.empty, rng := { ds := (), csrng := () } }
  match st.hintBytes hint with
  | .ok st' =>
    match (FSVerifierState.hintBytes { hashState := hs, nargString := st'.nargString }) with
    | .ok (_, h) => some h.toList
    | .error _ => none
  | .error _ => none

example : hintRoundTrip (ByteArray.mk #[5, 6, 7]) = some [5, 6, 7] := by
  decide +kernel

end FSStateRegression
