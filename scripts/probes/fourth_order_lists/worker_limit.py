"""Address-space cap for the independent contact-certificate workers."""
import resource
import warnings


def cap_address_space(gib):
    """Keep stricter inherited limits and flag platforms with no real AS cap."""
    if resource.RLIMIT_AS == getattr(resource, "RLIMIT_RSS", None):
        # Darwin exposes RLIMIT_RSS under both names and rejects the requested cap.
        warnings.warn("RLIMIT_AS aliases RLIMIT_RSS. Worker has no address-space cap.",
                      RuntimeWarning, stacklevel=2)
        return
    inherited = resource.getrlimit(resource.RLIMIT_AS)
    cap = min([gib * 1024**3] + [n for n in inherited if n != resource.RLIM_INFINITY])
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
