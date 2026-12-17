#!/usr/bin/env python3
"""Exact all-subsets barrier for the current half-rate shifted cubic profile.

The embedded integer certificate specifies weighted independent column sets.
Every distinct set is checked over the actual BLS scalar prime. Floating-point
optimization was used only to discover this certificate; replay uses integers,
Fractions and exact modular matrices. The generic implication is separately
proved in SparseSupportRankBarrier.lean. This executable replay is not a Lean
instantiation and does not give a new operational threshold.
"""

import argparse
import base64
from fractions import Fraction
import json
from math import comb
import zlib
from flint import nmod_mat, fmpz_mod_mat, fmpz_mod_ctx
from probe_cubic_parent_mca import PROFILES
from probe_positive_jet_mca import N, P, BUDGET, charges
from probe_shifted_cubic_mca import PROFILES as CURRENT_PROFILES
from probe_taylor_difference_filtration import coefficients, kernel

# Lossless encoding of explicit natural weights, permutations and basis masks.
# --dump-certificate prints the entire decoded certificate for inspection.
CERTIFICATE_B85 = (
    "c-rl~*^Z=Ha-I7weeD-}9(boay@Nm;5K@C84oCu|0O3H;yC3_O?cZaLjLOQ)%E+{4vnwhFcmHkMHd{6=`#*pCFMs=oS$7((ly&>t"
    "fBoA(<h0W5Z~x=(|Mu_y`Y-?XPyg%R|ATKm{m<=h|NHO%^3VVCfBom*{^7sX-BT?&jeIM4_nPzGt=w{(t&N;(-M6{cF1f8WZzYX1"
    "YN|aq`<0dLult_;)<(~%wLR_YzVcpex7uza<<jeHd8AwJsoSs2k$S$_>y?&sxBuL7$@V_2jx_g;SLEHwwy*7>=3Hg1b!(;XwsYIV"
    "-mJ8_(<(dLuiGyrd#RdlwbxqvUTN{!>e}|*ndWV`p4OZtwRsyQ&py_$R~*g0X@8sQt?h2lk?aZWV`h8qZUUY5Dmmpe^Q>!Zd#q7g"
    "$vxZGIn^=Jvfo+zR)#%dFNu$7!nfbDci-h!W-T+NJWM7gh}Al8xNk_wK8(G<ZO%RIbB<d_fNiv4pP+UVUN^ywcC$C&`Auf&W(S;7"
    "OL>=iD<*pWE!SZ(DE8nx@zG3XWAwyNx_vS`ini>4a=i@`{OohpId84kQA-=8*()VG^uBAeldvagDRn!Te6wGjHQOond0X~HHA#0n"
    "(we4ykYWGdZlw+r=9>0zw`z}Me`*4&w>-<RqsYZ{=(bw3ziD~#eUtYb-PFxQHBpg~=dxool`(k?dmK}@K2x8qkGyYVn|2jDKlH7y"
    "x=NaJ*jw8#?PW?+O;xwO`Zk?x_5|7f(jLZsaq*FoNpjiy-S{kfm$B{9YRdK^Cg8d2%~WLBD>oB}J-=y#U7uu{WgnndJ1{hK?w#ya"
    "d$ChB0o&)BbJ|<BjJ}LIaxZIhJ$f=>Cp-N)&}%z3lkcd@rLax??V;>f?c<oF?CWCBol_~PY`Y1)*q_=TnEX%!yVKiV;5O_TYPS#B"
    "ZXGQ*O}4vZZ@~4)xvV~JvknuP{jr^?X=Sxr+<M{j)?xZFGdImH8R}#o@HW;o&FIZk_hui;WLVH}lcv4Mu$#xTngB;K8QT%qec>jU"
    "5Zlde$69sgVk&G(Yv0P<6wst^FKT*g0`DeRQ<!N&utzb=QcU0MqhMt0*T?E6MM=pnm5F1lZRg2*qRrDz!R~{J$PU_sxSPG>Mzsbv"
    "I8S>i-s@&BYKLh`kvWu`>48Z(uQYbr%XHYZULV%vv~G48x82Fi{V+{N^GqS_I_A8%fwS9(>D={Fc}>%DKIe@KG)#^r|M`!%znNM6"
    "fByBK{^Otj<=<pkYhCu=zU|adMEm?^hyVNk{P%zP?|;X>{-3}7^MCyP@BicfvoGyw(#?#A>Au~aTjOc$t!}2a(~kR=%{-Yx*iqUk"
    "+{^%)8k()N-!(DV53$5%GH#|$z1;RRlXSD!=r>cHJ#Nb`p&4;Rc*88%U)m{fDmN~J>0P^-24(wGvwmh5i#^%R<kG9%a62!vUiL0#"
    "fXZ#!f9<!^&6L{A=Hi^~8r<xEZuar*v)UV&zT0QRY}~5-z5Twur9GEfYcrS0M0!JdX5Gy2+AG^<HJ89S+)z6E#QC=RZP^$0tR|Xj"
    "w%R^~U8+=WG9-zAw|7h9AOG*|u_*05OkT3Mw<2-z07$DM7JGP;sfpL*X3t!aSw#``awZXb<{~?eU`)Oyp@h6mUiJx1rY21+Rz<ib"
    "Q<H;<jC)oPOY0Jr$+9;+45x^H!F(fGJ3SMQoyWRP&7{{Q`ixoUs7<6Cn;snNTR9;U$a5jTBjL#rKFD@Uwl3Hqkv8<?L8R@aD2pp4"
    "&uk*&CM-TN`gqCIKDP<ao_Q9@dm$GSG)g(71d`#<p=5-C-LHHe6CJ+aWaSdHXU@_=6Q#-8HP@uGq>OeJI-P}~Lwa^>NP8h4li1dg"
    "+w+<jx2vcNwjsv)LUQ#IUU@3NOL#7}_w~`_2NwB=RwBQBLm?%PB~>gscbD0aE}6_sCicX7a;a=h=dzo??fG46k+xL1>XtU$XI)o2"
    "9Frw>qDUHc%aC0=a<R{AvTJ%iEI~(7U5aSOXAg({sk+;V<Kv-Be%+PYj>rVgWyghbKIj#4eM=o(oPN*C3yHQP)W;His*$gVaw8QP"
    "Omr(>ve?MT#9VYo(Y(SZ$EI~@nC_o_2+ZV=_z`TDJl%{UYF%6DSVoYmNGX$UD>vE1=$GG4uE~VinVINKXeL8DjGCo<LrOa(;VLnj"
    "3{f_a3&J%i+QXYT$6Yz!65@QMmiaYH*`5k<ywJ?IwX)v$opZTSF`kzj?(XBr71N1TZ4xC4xDYF%+&ul1cQRqQ{oK0g+<Pgk%$`Z!"
    "ja+e+*R3|$$u6Mu>&R_MGfnm!$3{-5V&&mXa!Xpu{V%dA83`BNc6&U|W2Z~pZ;JJ)oqXl0-xc$cri(H^7Uxq@O1tcdO$T`}?t41E"
    "Hb1)N$k}e?(KZygA|w+$TG5fYNd_BPjt`%@lKA=|OTZnJ_LxBHbqcb-=&oPgdbH3)i9;W<nvJKQD4R(YIaP!vyr+kB?=F380t<4X"
    "?xy-%&i$D%yX4s}Uy~l}=JU(_j;*{DGRqHd9%Kt-$n_MN&Yq8<L}im4xm=6{VZz^>g9)a{KNb0~CC@Y@5IYTbDtL9IWhX>%DEUnt"
    "LYEPc0<V2+EJ8wt$JMy4-8{F65+O=_RTA8H)4|ia%rQR?D%l?SAVI3<iuu@YKbGYmu$7WymZ(flT>@=-2B{yyL0(f{7}$)ap@;$_"
    "Q$9vUwaUW~XSiV$M8)9<qab-e9kGqXxe(fr=b!RKb^u*?bO~`b2`jsQlY$o6)FK~cavoCXDr3_8N~51!5}mS*ms-B6lk=53{<<_j"
    "CQ7MfK@43WyZAkmohKMM7hC?QNpvQ~hF}XqS^|nyP8-~~k)WMO6&4j5Z&KIZ4$Q%eNs3u0)&z{Zy3}dNz{z1%*<3r5u^huT<ZYsz"
    "@-@1~MZ%LgAbTN0i-hIfO~`#5G`06@X0z$YK8BE<VaxU^M6dk_(4Nv!k&7cAgDC_qZIcAcaiv*W2i!)c{c<Di7}(*FMZR2;G^dVp"
    "7|K^6jsvGBlJi?y6~!!FKa;Wvf%`1iJ<4STLG6X79kL=I{`Rh$c_y#?L<Q%5s)f(I_xhNvl$gq81E((Q)O`iK15JkOO!hFc$puXp"
    "*gmKeG%p7|WZpbjl(Q!a#Jiv^ig+9V%Qx8(C<LARNYGKx*q2X{op6cs*_SSX$3^Yn6OVfO5%rSVn4C;1ZMmLb@Uyfd`8Q;pUPGLB"
    "NAyTB-_}Y6JJLRG`a-NpFi+49W7&l<C2B+~vza}Fw1?W+QRPrz-B0-4g;ubb!kx!YyEl?Em$PwPI)$MC2JU@@4HSBl&ydo4WIE1u"
    "ZZZ%iq#~DtKd(|xc}*q51cGImx%;m~k9W`W$n8ADijS}KhjFDx-s^;qS#Zc?cI@Sn2pv6=43egFB;BQVL!QZmGCdeyvW5~Mmp@C5"
    "vP*ADU$GtK1cH?ZY;r1ndt#z0DqQ>AeQ<=V7J0R#q=>?xp#Z%4ea8&zw(fE;u8GwF`$|X9ub9dAlrTRJb?%~k_kzpS9LS^OLsOIo"
    "M!KaF`Vej_uAK4~p4Lf1hR2p>#pz1zNN~j;QL>xv(5j52!+Xg=Fmfn>>hdO+^L8XU_5o9UoXF87UzJ1Zx~+R0O;O~umBFgI)A`D2"
    "OjjfV%QyY`YnJpasXmDG6|FP@AT+rSp&u8f>z-fe?v6;_BugQSLN#oqY^wyeg<Pi8vkCh+Ix-QshZ5w=5@DA%d+=8ThMEABNmTK9"
    "7Tg!e=_d{Xj42a>rD(Tt!gn1V4@ca%q@MEQ#epU&x<BZR9=q=JNR0U-nIU--2?+o>PwJ-u)K9cnj_()}H0~!KPwrqGBPV<**Dhb)"
    "6es3-vWy5wfhMOR#m5F*xwPI6{>;iTVSC+AD?iZ$G?hwoJkH_BT6pk{4lBJjt|Z6yP$@r_UVWi~j{}|YLX7!Qf~bAeR&Mt*F3Ma^"
    "a)X=LPyCaW{*g<s3R@grOGu+%2vWfx=@5Z|Aw)_jEj1M!+>f$kUBR=|wJKZYNC#)HR8jMkufswt1JWWEwa3_=FII#w5G8StG_eRe"
    "%>C*$u5ZZk!@0JnfavwqudcWPp1coM-*PlcoH=6Y2U-JQw*1oZH-70nUUcbg<r%W{)}FHF<M;g|$P<~c+~6%)fg#IQ71$q*lPR`m"
    "ade$!ZSa7JQ^-gNzjRYI2`QrB2c@relE9uo`EaW3akSIFnD%{LluC?wv`Btj9><;@`#INzIb|@F-=O-c5K*??)l!b;$_}BP$Ul2*"
    "G7lj1z^6+qalf)_^9mycN%x6}OiXK@#Mzd?tQUYR<y`Ki^2pRvIwq@rR7DEz`C`BJ#OU>z(|H_0z7Xh>*zqZzd<@f{iE`??Ha)C_"
    "H&0Q=mCi)v3CLc~Wgh~Cp5aiWJ{^wgzE7!_2Se!!Kb7*7k}7!2&6TUUhFqnKsUWLLI^@a#qy<@)dhn6NvZeN0Sxwc&CB7|0Y7ai-"
    "A!k1|oFTpb7!rCW#P&obU(cjJkHO_%Jbs*ykmUh7>tOI!Pu`-t@DBD?Ozm3i$s;m82&b1*>&fyzo>yM$!3(+jSkk=ZS#=@Np>(E@"
    "k#x7p2XFb9F3>u3ADV>hHr722p3b9kZhXEB?o!sh*1J&q+nU**=7{{BzqsUYXr(7BJgI^I@wB1qY85swr}86LLxN4o%<ghh>bA-f"
    "Ohr8RSf)zoLICS3kqx(zC(w}&4v)U`1zn1q7pW%Y+GH7X_Y9gcmRt3ns-)#|tL6Ei6Ha+L$P>59CclP+UOJ%hT6X9~IQ~pCpMxPG"
    "Ne>#c62VPZ9DL5jUMGzxp>|o+CexG^fqO#Db7J`lAIm=GbSVhj!_!3Fvtn)qlq9Z_pwee<1U<!;rJ{a39&qbH=04Do9I{+_^{63v"
    "jFe76Y`9SOQ66FSFJ1Dt{La(-#)BwdD@gQv*qBa^$gQH_`H+*TCoNghN#s_!53dCE>ON`JlSKE}CM(M$RKD6tY@A%LpdZ;tx%YA<"
    "E$h0{ZMxk<O1qUPA!8}$HoY#U11dsMTWKMbPaewi#^a9dPn>fHo>SNgX{fp79#h^g{dfbpk5^pKYpGu;pNUJcix((7c&_uHAz>vC"
    "@LcQaI{DzOVA<Vwc2|W%uBX0uQbVeO*~#p3%t7<}tk|**FYyW`dd9d)9haAFm1)}w&^>gV%CZeVrOS9`h2~4P<<ujWvgv5DC*&@m"
    "*pwQ6yXy05isO|O@N>6=2(DI)?2Q^TpEQP2==kh*Dm}WIO^zlBJqgYDL7dFmkmyrBxri)CdgOYNz;#{Md!2;Z5>CbZEqM@m@THUJ"
    "N)B&{)J<Z`2XBJg5smb;95{dCdm*OmHgms|OMlgge;uyW<@N~sN?s`Dah<E<q4woa(LK9oE1Sv;9x-|XR^`a*m0jg#JPE97SLsKu"
    "t1Ls6%R1Mzoa|&>=Qz|~c#6A4L8T`y6<seqtt)Kv1e`nRDsMiOa%+xgHe$G(d4E<Pe{`K+*TZ|B?E`^h_sZh(h-c}3@2d|(F`shc"
    "2Mdj32D%b+OCU!Euy0Qk=W^0)!^>&vHmFCIr<}O2!ooVp`>K02<!_sw;26(xf^)ypTMF7_QmVtKb(~C<<7$#|?pN5k>+N`6zt!(S"
    "^tZ}8ez8B2uY5p4j>6k%7V7of^L^59RreLZj&b!k<y6UrCo;Uxph&Izk<{`mWjPT{$(JhD(~WWbOcwMW3i1I1GOJq_aL=P*Q@LD0"
    "r0VG(si@b%>*@IMn|*TV1eQvm<9Duv@j7A8JI=g4g+uLw=?vw5J?C)qwig#&*+-~eOw8q!Cls9*fu8J!&4Wi}-#iyS1oFL2WhxlX"
    "N}yNW(e40K6-=PFa_spy`g<j;DH_1EoN9(QczO2Yq$$Y>E3<od+*wj<f~gqUdUROVTZ%e7IVc10B`tj+(T8HhtD@`&oO@iTq+63~"
    "S;sD3jaI`WYp>~mnVJ_R-JP$~nE@8{J1O04GPXsbySwtLFv(LGOPXHV2^gC&)k$Z_Zx4Ad2SL4^qMGuVcObc4QCt-Xj6A<sU2P9U"
    "?S9QWvJrAfZ#(ek2<V<BdLD;A6Q%oYPiA<CLn6bQ+PpYEu3{}RNvF=!_eoKDg3ZC9CwxyuYs;T|+H9>;cdU{OZv0kH7N<(|4&C?i"
    "O06ntl)dt)u5LLQPqdx*Qf(f`44&Gz$!FA)UaF2Bo1+1@#wvh#rf$61Yw%Jl+d~BTkiyi3e`YJMMk_BbsEz92qU=~(cfYHn^fX>v"
    "m9HVp)>LRHLgiGz)ifiA)b}Y(1L*}lY3f+ssG{7GS6=HWsqHHRH+B7Xc@Wt0Quf{3=m|$UDfOz9x#!<cpqacd(Qc>N6#=~w@4S*h"
    "&oA<o;{$F-wTSFVN<kg97`XrToZBj=66uW>b6uU4myf~*sJs0LdX^LKlq=g?=g~e-Vx0Cr!Bh`*hE%f2Qx&-j>V-;7r4xRx({^zi"
    "r%vl2Dvzrm*`<qUpkmdwPeaIh1x~&dD?U`j$J;%YZ+2&REyrs--t@9>R|?p>TRg?ng^?5<HU*Sh#oHx6-rY`~3YuTyBH*}{s~JN4"
    "r-q<Pmyq))$2hvgy)wS9tE_s&kV8^Bqg^$JqS)Z%C!6ZT-jqc=pj$8Jl&gF4BAYRF{gq@@R4|VpS_&FHnS>R2?u8zdwm)}4&%uxy"
    "|H=_$J-If|0O`_umd2gZ&L`{PwqNL_3EZ@LT6)|xdY!w-rA!5jS(!3yowU=<!&SN%<w^*9V#0gd<;h5;EB-6_v=V#jyt<P=`Ay~0"
    "cJl7a;_ha8LJY8!q`<2k&$POqgNI7vo)v!Q?vGa*1pA9Dx>_t%W$^l!1nZue3R<hDVbx8U*KgZt%5eO%1=_u2Th~#+tjOM*^iN<d"
    "yX^G~Z_gF9ns+r55X#<iI*<46>g)8b4tz)QMCPbhLdgA5QzxcJmCKz=mwn8q%^(lY6OYqN<mrreF8^aB^m=`#y$~hVQcW!C<172b"
    "j9z%G>!i}W7c1))yA<mQW|m~L{Ml+caL7SpKexZHlhbuGu~owG)<4-@ua3EwanY)H*iSz5l*dnwa`n@{U+c-qlXjN5^Cp+7@}&2y"
    "PVb~Sw>*1=!y8<aAX0lLLVqdM$DpXa$PDchavv<C3*1lpO25!}?I$D2<*rwwvxkmkk=%&ZeGNzSgMD&7$(m9QOr1(zbOCwSMxPv+"
    "O6z*_@49-WyOd$dlI-e5#;!7X@|N~1YraoY`Z^7lL#=~jUuAHgQaKrBbtx#A+;712SG@WwF#Uxn?+D#X-b3Q_7X2y=<GJ4}+UciX"
    "s3|R+PP5CZ5BR*MQ!HBZG_GX{uF8Y$%d>BVh^}bfkKlo#_YHY1GG848-uS*BT4Q7*95@Nd3a+nxg*J}ZfeI(%;abVLG&hv>i^}+R"
    "qUcqv)Hij<@37p%9nU?=Eqk%?iWyHhcUb`MD=NCTZJa{dsm=;+dUaw-9qT+rAGKOIs!>{OyW}pd^f>as?&|8D1Tcp{R81%M?vDH9"
    "gZDUvUGIFC*%gHHrh_eexsM&~a@n;$Sj<;jtKaU+dL>`EPov*GK?IIbl0#9V509PUC$H7`WSD2hPs*bo=;NjGCIrvby*jVubcc6j"
    "d)={LC0hHh+>0V?S%;<U<7}sKsQ1%lFch(PY*^j)d!ECyzNhrK<&lxv)kvLB<LXx7oy)o2=o(sYrhT6Wj<0vJU4Hu1alMFm>-RR*"
    "dO{!d7FAWnyxH1&%w1@grj>GroT}b;dtZz?ILaxU9S4OuIVsBRl1`^X=ClCKb*{D-$BW<OHjh_Xa#KDZq1)cpLk?)3TwblGfoLl!"
    "<XKZUoU(VvYK|k^w=x>9r-I9KTj~9io*MF?rXTP)`cc(u8b`L&FZjtD349M-eQ);3Ctcyd#>-#j>P=tMOXpQ(Z!fb~kd-&8OxejH"
    "A!bi;6xSnf8(OEC-BUr;JEI@6!M&dvuY#g}_0{>U@9uC8j_H@--1Uu2@S8=6w{4|V%}1af>|faq*Ikwu6zpF7_HOig;vugAP3es%"
    "I7&K!OHDqM<E?65CMybu*J*P-Va^pj9xvQaNIp-n=G_M#W<T^1T$#yHk0QE@$}X^$u3<;-;7A@td&ylox|GV?j?_O;k9-U>k5;x9"
    "nW5w@LXL>gLDe2sIUVR83g+WS+|j#1yU(AIO~OCb1F`Eqh1@Yt!Q2yPO*h&n06a-VCFu07dSbDq(_z8W$W1AYGtW4qw*{R66Hn5W"
    ")8$s$1#ymOw@1!Gnm%HosK)D(3PWX5udDsK;QAZ&oi|dy?y}42(&$$$(HmD!ZbFu`rjz6?u0p4*P_CXV^{qQnSK7QNHMG6xHhmiJ"
    "#PqTTa_`;|=mX5nr%i=-d=5ya)zg=LRo(QtNl8b$+w$<xd#Lv*{7iMqEv1jV7h$*#dJ%WIER)1r9}D#rdpREFPTs6IUd6_)j<$6M"
    "B|JfN&E#eIzj``b>Ivt(9!4JH49=EvqW3YbkrN@0dTI+zru6t1b*+?rLKy;}bP|~ESLQX2?6GJ+y;i3%<R)<4dj`f;X4~rRJ;2fj"
    "n-QK*nq`-qEX;D0zb|brihQ0~&3Eg#FVY$5+-D^<+>zW{1B)!<iORh}qo&hW#S@<X2`{sXs^MxpxV(EVCmY$?DVVQv;zXg%HcqfO"
    "R42>rRA`%HmWOeubg)r7Gd!ALx@7L1R!h#=+p5bM16acJRXW%52_?6W<?qwY^;8$%#FCHdJJ+1!OEBb-<My$gt{CykP|A16g`cs<"
    "bwZ+fO^kZOpHD<-ILh^PdKy@Ez<UsSJ5%x=%w$LE0;AL0Ve+}fwOmH8YEW{Yj)QUr=}UL}>P6XmveU!slTi1r!F#5|v%te6?{T0h"
    "DWTJ%j>O)T=%X3EHv>oST-#@s%-dS>=}4{pD)6Ymznto#B<GFRMZFiRT=vi%MfVB$Yrw&Kitar@`GnH#-o`3}T<S?7dDP>jHK6$!"
    "F&+8Bn;yB0?LD4XA+oJwIF5($F*cty)wNA>H?`d>;`MUr)3e3tan$pQv3!vsdZnd6X0do%&<U)Cb!s|wF>loG^=jDg1V}p2d#=-p"
    "<<k!%ofabR9Pr%Z-Y1vYuOWHw#gu3BA(1u@7T-QKD<myR?2{Ai<6L>~!17AOsK-Ost5jA_$G^1mUY>Awz0+w4J_)zG`+ldt|Lr-)"
    "m-FDtEqe6WPhaUi<uKK}J?(uu0X@6sz9#RhrjxH(G@q<(S3Kjr(`T&CqZw)3s@}+PCdSGsIgWDhsq3Kk3^gUn%W2Xe<n}?&bOQU+"
    "7gA5>MZesQ2av9K<4OsacGt}#96^5X(mtIBPnFYz`@D)<Uv)d%Z|}v^;CT%1>UV(S>53EkDE?DQ!bjx1Vc?91doAdsI=#c6o-_?a"
    "wUbDnUe}jdtn>Kkp~9k<C99lsmoMMN3kNFmob+zLy8BDHvTA#tPTw=w{4i<nb^ynp@7?$Z5cOj?z0<Rvvc!75CjK!|UgS92p}0%a"
    "+kw0=<}&rc2d`q^y9Immn%XQLboZ;nAZw<<dtT)1U7-XxmG+s!k3PZJJ%b~>3gS_=QEB3}y+5$#!|dRFaOyBv)pKY4*ioMr_1@mn"
    "@3(MzolQDg+i9p-mt}B(c}i?cu<ULz$7=<NcWvcq3p%YX`RaC2J4<nb8g-&Q45E0wd3dvFmSdmg>bI0J^awA@gLp67)>x?KM%~&<"
    "m0c~XORgS&(Y&lMk8sg@X{-C5edrH740m_GuTHG4iebz5T8|P2j^DjVc5b{fauQo@r#G{lri1cDNxnBOsyszHF^#VAeQ?zCMOE_)"
    "F5!K8+D-yf4>HE-IbGfhw9i=N5|(mP>SoQMq@?3h;z~Dqh0OC6LIml|-+7YFOAwe4U3^J%`dp(&oPN!P^3RmG&jVp%&+MK=SMF_D"
    "$9ub~ZfAyYz?r{Zl;tEON<L#H=`;gWiAXM{u7|M4;qy&en>7PoR9!f2r0sOK4o{~GGj`>Hyn$7wV(-(S>H*VG?tJD$0JE>otywN7"
    "eAmZSPxjI|n(~2AS;b2qg=`8Hycu<@EAQbvE?)nc_fSWf^3uP6DPJ^Dzt_ojCDHeT8hTBF&Z|@B8CT?2t{HmuPk4>2dO61DpXN1E"
    "HZDJ2Tz1Ee`}9{+;<MC4hf$<jE;esCnvS}4Nxf)(z(Mt%UqSO)&S+%zE^6n)a@!|}>6wqI8$7Q&yw{_G<VUdiQ&GM#A#sM6g(SWG"
    "=Xev(o%<zskL;}yqaU61BBJ*W`rXa@^jFMw!bkZ6FZa5q_j-kok`1p%I?QYrX7{0RZ^~NN9E9g2sz(Dp5A9KnhlSo^?ft#mOJtrI"
    "nu6;2QS$xJytou~@ynG27H)dGUN&B&GhWFIIix(UMy;raO5-Zo&J*Qi5iONNhvnrj&!e}ih@DS2KUUyKVjj|=;l1_gwDx*LKRi{w"
    "j;ZbK^qw_mFp=S0&N0xg`;ID~0^%6~zXl`jxnTKzZ+e^ks*|mKVsYi@)7AF2KPJTbCGHF_lDVJhm#fKF!<uI{$}yiMpL)ccX9UzI"
    "MoT-%vU<iwH3OOR13$ybPdcJb5B=84`S`dUvQWowzQ!oZRm?eIbvg6)j?*>J<TqgC(<YP!lFl^GN@v94)P~YEY?ZF2>$jv=pI2?Y"
    "u=AxM=5&&ihqrEdyO77?-fmTVTJh8-yboPNJT54~^83u^UWd=cdoVSLa%kD~(BrhIHibCzVs=|<eJS!`p8q{_0ZTY_d0&fjAmr1J"
    ">e=<NA0~C~?HTT~ogl1vtwSx?{qzX!`f5h)i6q}B*nWv;=w#0?vY>H-8^u8$|8xg9*?VBbfU)xf;ngYWq*HgCns=Ux7>6VKGu=34"
    "C7sXG^A>Ib=G6(5&+M(w;jXJ4-RS|x1C5KuB#*UR%{8~4j)LOs1U@I~a}>JW4lj@I?q{~5f4TE_Jn8U%?}9%<kZMRBUZC*wn;Hm~"
    "Qry{l?G78AXVg8c^oCZaY&vCK`SN`Rqnv=PT&;wD%RTlU`6|8nY~vM6s_Vkl&oR6T6W$I`uBM;1&fvYoI8RIeX|+_7!s#U3kGiI}"
    "jO=N2DFT%5XMD$7>5Nx0LuH=MK(8x$`KEdK%qz1BdGBSPGi!Si8&1u%j$Lp{lA4aGTpk~vzKfC%)r(ig&b+sm*!F28>ix7{bwQ%x"
    "$0{V|#qn{UEZ_Ug+s+F+dfV{!;>(>9?_?>R=Vi)-_Hn3+JkWXE$2wlz_3_sH&PxxT)0rMo6PDXfCsSPWv;sDt_!P3sXMV{$_dN#m"
    "5nJVcoxZ7FuyW|)<~z}w+ktgbn&pf=d0xbOhPry*s`CQP(=zZd9pLqCH4<)Vi+3F?CDQK`y5(x#xYM?Iz5BEY`mo--@|~VrpXrqg"
    "|Ei82aY~f``cMD)|Nf`OcF6RWQ3utSQ3kh7-^;b9G-p3w^@%Fzt3d_Je^vh&B-z^>t<+Y?Dfrh3W^cZ(dF9SLVQU+<_9XA$+R6>Y"
    "@2@0Y_4~`Mol=G>+5X_szvTkN@qZhT9nbS`wbr@#%>^Md?AQ}e_UH|38)ZQvEmD)w+p2xdP9qqP3uF46+_f_8*V3r=Fg@dSpL|1U"
    "MgIoW=B?HI_#35UV7Psw?4plVVVW;xq_KB}iM!SFqNUW*S6^e4r?TN8roB+#CEew7eL~4RtH9n<n`=N0UCTo7kH2MKH#$7--%1OD"
    ">HP3peT>}Fm?|Cft-kHNcTK$~|5h$7!ByYjYUdAAPxf(_eW28OSH}t8nyJ|T>|C}wJ>EKkhcnm1tfKl?TZyZ+OkwIACh?i`RMZUX"
    "J-qT8D*ru)CUKs86OQct_?zASYtNk@|7I`SK5Uz!)bVfD+B?euO5WEuQ{AJD3RQmdH-azR{@)%juUd*a1^qV%#Q)n4w50i}RGuIA"
    "Q<;dde!&;NYo9sI`tmxQd)a2)x!1{i+HJHGk@h_L_T1C-5}xtL-|o9EzTLs!=i6hKzLy=Y$voe`UCQct+40zYO2uDfl$k5L4qzeg"
    "dH8Qbl5hGwb}M_EZY>_Z?qy#W`0h;!?1~Kgm{6*l+|5+<0xSO5TFLMrsF_>QCw^a0Zy1ciN3dHncdCs%Jeks)xbd?+BRdvMYu7SE"
    "KI*d{*s~>mP=y8VKS&VF*NnL#+<)>Hb}j7R7ku^p1Jkp#H@xuGu4yjAf6z_)Olp0l!S(}t0r4b0{J;cJSkX|5T5-(&tcDG%S{$%V"
    "%*_v=n}F;vvfU}j+_@BH=9h`Ti#^{YkWJA>?O&mNSY-QUvvqd?*Tf<XGj4g<N3xT%A8szn+`YKH8L9^+vlwRMs(pL;=h+pL{O}Xg"
    ">t#|)8}j>n{~LSpT2nGjG1FzYk6^oMjY6;6&ZIX<#g0>haR}T5Z}OPUq-<ue?oHAe3u6b7N3+jnH=?3OxB<BR&Ec483{09Gqy1+i"
    "xTk_PTVR%48$9m1JME-vvCp;TD88V(9~SdF&W_vNDW%%O*{_)G<&i5#U?!#6f9Au_%tP2`?q-TA>j&(!`_D`y9nrB>fo%%*P6c(>"
    "&sY~=k7{zXqp;h8ud4c4F)wD{8)ohse`-EOt`h^0F-llse$h_Y{>icf`<aQ_<hjjnu^xrJA@+}oNq$@M8$Z;|`**V=)zr)k1nt~^"
    "K<;{Dc5&D@H=>(O`!@>EZM4Q6FjcdE7AY(yyO36S^DN|P>`!=mT%MqTK@UR_T|_oqRMu0Nc&EKnXJ<rG-<AElSw8b~-R`Abe0ywj"
    "7k0~a5BcF5*{+32DlOCO#a5Xy&tHyY9)IwoVz|TJ(oowZ!MwpFc4b(H!d95gKAV)b45WG9$%2u>?dqm(rtSs<aJTkD(?qsW*zLeI"
    "8J@BKvqLSH<o@uHeXq+>Q7!YO$^0mXkzK2Bt?U&smu1hG*qOmar)u!{`taducb8))XWClUz*M)V?$SPA0)d(G+Ql$S)HyywdUikP"
    "Xk&ZGHjPi)#Alx}v3z83+X#=$VzV;FU{SIYuphevkl`^+X=b7e+cu_2m_;iF@ftvD`uo}i9-INjfK4vT?(5KUn{R(icG(RGjDf9Y"
    "F^}oFeUN6@1)S!u$)25RDrw&u_O&U^B5MBNfth(VW0LtxKDv1w&L)2l-gQ%yVK#*IEDH!}`k&|}I=C;%`hm*KiLjQ(;H$ZZt$<^&"
    "RY$nYj2j!H5=UbyVur+SkbUTi_Lx7}EGn|AZw?lZY_N}&H0Ezbrr4S(GmDw*gR&H*>Vg%(HO&bG5R*qSE5dG+hGz!v0N{Vpn}whO"
    "jAjn(J<Y!kA~O4qomE;dU6KWg_SYb1dp?%r2+Hump4voH>}p`o1m|9wl#V@tId>Baojkf;oVY!e3B{h=z70NMy_BI5T@v5lW5(Gc"
    "0ejAo_0?cklfAmkpuH&S!^_(JU~dtA25nZ3?%gA+ghYms4BDC&m>f*vpe&16?3D8NI5dOjDFMOEDieF!SLVhxyQ|7$^!r^91V_Ls"
    "tpe7R-!eNjP@&DaJrCEHKsgf9rX~YN77R^RKiM4<S+zwp9nZretpo%%^T81%(?tr9uN;qgDsy7ErTRT@R3a9(XVQi@(?S!Joe+zw"
    "*jV&+*9z2Xze6-<j=1roxxfBw2--56r$#nA)Yi#!*k7;<>#YEeb!`?XTAWacTCmp@0MS@TCY1Lzr}76b&3CeM_FVQumWEl#V((;j"
    "gRO2=NOq7!`xfRdoAOymS@8#z&zwP|qyI7NZLiA8tiSSL2vkiI4UB8)9iRC9gCWw>MmU0glMN7+^bd&TYvH&Vc+d|KfE{vWm0Ras"
    ">~+=b|LVE$nHA>sW?+p7Bs(;)IMq&={eh+h21ORQZN74G^q|9>&jz_qmb4M)B5;aUuL6ksWox)Q^LFc#+$RJ2239P<Vn^Gwe@!fr"
    "v!IogiS=7U2OMrumb6UvIU4M;ha*rV8`|EwR3712aJB@dIH#$c<nxoOlYEYWKXdl>v4$N>Vnbgx58SD%y@CE-hENv4FE`2k7q*H&"
    "K@x(rHbMSmi{~I2)7f`PAK^z562ITc@Pfl4H~V@SV9G2=o$bnp*t2C}Dy@n&ylnxI7&GiKERgAw2+LlM1(KA;r}8a!Dao7KhnUlR"
    "mO-)6znJW_$TM45shHBi`=c9W585nfWp{1^_uF?)Z6J%i?{lBr^B-1{C^JoaY`Q$nX%W5H=c;T<HAxpc4o|!Ov1{eOpE-rB<*SpB"
    "xqj?wQ6QKqJK1mBBlC0?6!80tUbPFZ&z<v+#e;^@EzHVfg}&!0O)@kDKGl;{on&nBa?wXkpGD~Q*I9Lm_f6j_ENM2cRuSTBrKhIL"
    "Lczj70?+<xqWi$}XDIN;fC;p~jL9M#%h(UQt=p8_jD~$lVDrNr(fKRW*li)L{YqtPvzLDUtS{oT?L^pRN6^2Jgl#1A8j09yHd8hZ"
    "y&8r}%+wKclI=`C4e(2>_Qn3%C#iOLKrg%ehU<EnKMiJJH?^59Q}tou{F<}_nLB$^`>$Cv`}m1M^p<;Cc7}@g)~s*aHG6I?TeldV"
    "k7uecdaqB38%(7;NiVjW=e(5>TYO#f_XBn2|0&G2YO!uzRCzcHCA%A&v@2V=+q3otuwG&(I)So1hdIhCjIy^gr?>6fL#IprV$;sR"
    "#%-<fetd%989OL`fp~G6#kWs4t`nRT2<^-oRZdpWH~imZ?fWl<$-5!9RH*T=;QmzI3k%$-YmS=J<k7#j{(nWc7Jj9!gogckaeqO6"
    "{Aq5_-qn!GGVv@Br@efop}~*~SV?OFHvJQ3kh<B<K|#zO*>0{`SyLnq#~#Vtcj6buFrdjt6n?eXeEhk?sVG;mzph&soN$ldZz@;)"
    "AoJI$R*-78b1|f1M`f1Ae#L-e`kMMJIY~^Pi85jExisTRrjHu@rq;uSG&5oNus6XlPgfYgr1EK!q;*c+F{@UvV`anpwoqaNbvNtf"
    "uluKzhyAX-sCnh7mMXhHoRGcqn9BB}i6r51Li{+>?`5vgLI*oCu5>4x-}%h)uj8+{UZ?XRZMswJlPpT9-#+9uHEY79rXv&AwCS>Z"
    "WE&sF#FNapy^Y!LIro#^GmNLmi1MJ)YG*R-5$&W1%evu6Gm0cPX?O<Y40Ox1-NF>Jf|KiFCs!!C-Q+^;lbfj|@!Y6GB5$IGsm6c1"
    "%!`McWRmU3?RJ_j+1XHOquj^~(Wlbs?6PO6w1e4eF-Y*$hh_4yqgU&b`SnCRX*kP1)lk<9O<*PoK6|ECYhtC?+Wr_cw1?+0hB~^6"
    "eP%EOh1agWu9tDuz}oVEU=C7R^{v99Jw-AcQZ{bUw3xQV=beM+qS=ev``Br93hf3r3wo$2y+vzIvL`Fl&g@rI=QJN@f+5pL-fHg&"
    "NU>Kl+*iRcBuq&J&|RN}YAE-b_E)+q?B|Id4)pM59=7o|G>;AZY|9kD5^h)R3w9d|X$O?i<c4jdPRm<0W{?W~1qsVzpu+@DCA6ri"
    "i@N{Ycg_rh@^xk=%!}B)2dh#4e&^m5TB1w^8_7y?AYkkM7Qm;)$36zFYfri?_R}kO&|)@qqWAD|zi8Grq4IFe)GAqZ1MM@IzTwDn"
    "zkY)P9}Q*=$ZhIN1+$|5qsi^rW7<=ZZJ{@2B)jaD#Eb>@{DR$1LP&d(itK6WBcojmAWz*?(}BXdP@^<_wY&FS@%+WDX0{`<+h#_0"
    "+lQ|tOU>9bV4?04-14L?#FW4sb*;x9|Mkg0x-O_5W|NS)c8fjp{Bj=f^p`$2gWx$c7UcSoAno@imT5<9P|+l4ZvgnThgw`mDh)Tj"
    "v8x#?bDxdq#Dsx{4RFCoPYq$EA1PC?TV*Bz%o}G^XO&$v(_r}19GY3eiu8^lOt>-wI%Z~YdglAg#;qGLs!@M7V@Ayb`$*UUj4y9z"
    "CC(3q>LLY+Z;s{1^@ZgpHzS*N6gqK<g$Ke`Gt!_556oxikv>ur60Kt7$1DusY|KEKa@xHHnt=99{stV)u<_mY(umPcW}gilYO-oV"
    "gm#0?M%iJQK<y%dE9@$n>1>ZIn5he0S9ZTJpj?r1ywFsSVkVPAmklkGOpVa#X4iDtjir1<Z>n9P_96ARYim~JV||ZBT1ePFklOQ#"
    "I<IT*NPh|?ZgY0D^kcOf{g?T)hCfDePfo_L#H7NEN1{t*E54E^q9O)>Bv8X(QO&dSrH)0*^`e~sEN{j}Eq?ZY=8h^E<?)KmS`$a0"
    "Ce^}pmYt{l%9MpSeA`>LFBhGv=E;(vq+u@#jV8B+e+1LphpAj4MjvR?T{N57;e&7qX-Qo(izmCKT({YcM4y!1)_rQa;2txy_WqSb"
    "sKp<xeErqPv}$9GxoUQ_;15{Pv%1mcmdzJ*S{yOFhLxGoo3v%qkW`t_d~$Qlcqc-3+PVzWnAI}1w!6G=g@f^mM1LbyvrYzo5(-g?"
    "1Q!8=UYIOkH64D0UxX7cO_us!aO7sB#6UagjHO^}awjUXgIj8BgQw}K$>JEt#v2J(plE~4{-UFvyI`gc``YeyiH<;UrA1lGK508G"
    "lBSJ%M!VHpK-<C!h|hPGcLIlWbwb$LbnQW;4YJWzMPCg~rGLOq*$1^CmQHFq^X&4N>jV0toloqSN!P3dy~cy=F>Yuvr}Ef-RnU{Y"
    "g}S#)`AXBW<VPSZq1)hqtq^GHZJyaLeve9vIsQWT_2Y=P(yfmTvrCo)jn+LLGI+>WosK@b4VVg8FYVXqFr8wuB6&*gk0@dQ&dlYl"
    "_F%v)__VJ~5A6Y%*p{K8R|*@EsG^Q9xe1f-!pLMDbmnT98Pi?3*`?n^SM_C<fV+niHEW!)pd?AnO4~Ed>M0z%8ybMHS6`-BLn$U="
    "M9$^P611w!!mhfXfM2=`+jGm4XzrU7%`D_xh~~g0JKLs_l7yW}3HWMuDdEjcMK_};w7nKms+H8nsO5#_p`&Dx@X$~4kOdqhnW#fA"
    "&i`(D8sQQ(yvYRJ#`9A@GACYWj(%Oa?G>3xYso;TU2*SaU_=7#Yy{&{G%0^t&%Lt%>mrb1D#DDR9i)L>CYEWi=s@{O0%>rMOx5)9"
    "h#w!@7&})(7jy`yg*3giF=i0VmrTl5jHE1lb4Sh0ACJt9$4pf!y<nrVo*5Z?Qw?`?O2O-ekx^c6*)hrhJuxzaerkJ{c4}XfVGx5}"
    "G^LYR8RV(}1MX=%LNNt{B^B+a6KFFmQPW%I#2&cOCY|{$;c9zQT7>P_AsT#K&F)z*XR3q+aYt$j!#IEeKbl*J6YO;?)HW}kE*mm1"
    "hzpBvqFr`507(`jHP2W!Z>KgtW}k>~f_U64QA$rBP|b>~Xpc90Z?1nlg+QFIX}#S@VmwWgKQbYcOWqm<m!>m#fI#*S46uW)Cl<uS"
    "l@*H|3&MMK()u(qKUfgE#$?*t<KH4{Y0#0O#Ak_Nd))OX?{T2beiD+IZ6g4kfPzIFWUt7OK{`UOL`jp$KAH;{qpE6V-%{OULdZgx"
    "EX{aRq_G31{#M*9li$GMcZ`)q0=Oo9=EqjMc#VonJcwj`7Ud!J0Zy`eKqq(8=-wmyk+2b*9XWvZ6uAI&3Jp+VbVLCS0%YJCqf;9n"
    "U~jeQK74FR4363HF7Jv_6M3gIzyw7dqmei_4I)u@uR9*&VV7*)jfaO!c5_TK%ov&}og69%h#9S88%!I_-cLFZ_&q?Nol_?&M&Iy}"
    "_WNdcs3;o9vNz^K6p8RM4m4KtS9ZY}IJ0kW#;gfi?b6bT&sbUJ{LFtb)bq$VOe&VBIeO3B&7+V>gBSF2GyG5<Sq;1KOq)#2ED0Af"
    "LdGHSzpH9A5nPrZtFJ*XF=j6kC=)ZPH6uvQ{^DWA)YUTqTj&fmr^WmiD4XzNivknm+m@QeNkMSjrmA*3I_=Mwc47%L<Bjw|brJ@}"
    "@bSE>AFZSI?&u`l<aE-~MDuXt8E3NVNyC+ahE*$3+1>0CE@yPYzSzu1;<OKHXv%Py26l37yy$i3nK-DN{NfYeZ?j1(W9J&4!;>{+"
    "=D1#_G@G=-CAyxf(oaX}me-&6n&qx~ofL6l6qe>Rju6AxnPt2xJSJM|KofAolvknF%7wOHAZwCU|H}-o45~!brUn{zC7A~WB(4a("
    ";k1ThRo8=jq(T+!YbS*f#Il^rYZf`FI9@4@RM{L&&za@N0~Uq=%(kU<e1Bt>hba;|(U<ozRw~GL11kkCe0tMVo#3H)x{Y&IV{>&s"
    ";NlxVw6Y#I)kx!*Ff$b=lZdlll!XlM5MeM&-jqlc1l<J3I4bh`_P=tsj#B|!NmG;dpfqbp;~sD-*I*H`n?o{nYN((B(#Ik-(+n5{"
    "RssHzjc0pFew)7qkygxxy#tSIr^iVqDh`YClHKas-Syd7WNv@Myqj3eaVkROFBLX4Tppz$%H8G@q(-{5_U4+RK}*l9@+?g0o%xP="
    "4Gk(dF=t3szX4yc5O|HMUfzQC%ib|sJurhC_d~<4efYun>ToPHNw3j6y1ERdouXND!k}aB3Ynq?hPQ_?2q)E=<pf+y-=Y)I3|nC&"
    "0kk%bxwAjt9*>Vkc9}#m&fg3K0BmzK089HEWZ@~Yuj5j9IvP|4KFCgrMp|43ItZv7!)MBm)R-#ecaT~GF4^mkN5kjnn?cD0iYH2-"
    "$e6LLnmUp?;eaVPWTb*LiJr~mSd>X9vpju3q8}A8i(p#Ib=Ppx$f63~l;$Sc`Nl9WNR-ZP6nCDSr#*XTOv?U*!MjW!zEU85i5ccY"
    "ZS|Z>rfh*z?5t?Zu*=I6P;Ie8<|glUd12g`eAu87+3o<cEJPGpv#t1vLWRo$18_zf?uHkz(4O6*<%+jpHkJzKM4g`{X-vxY>t@O*"
    "6EH7p_X?NE9Hm%*<(9zahCC>!b@Z{*sAG=zTw1%|%!6+^0#ixNVwyd7RAq3@)ME0Zsi1)wd~|^y%TJID5%98mVy|s~J~UqDmlo_q"
    "VyaOk;xMvB5GT0gEhsUYp-ZGf?D|~pH_Pp#Hr@3<9gDa1Y(RS2vr&BfpUKNU(x7?qwHbT+iD%p}s7TfXLPgMSO5Rzeu0aNf$|^vX"
    "e$q`oRn0p?aD%G`G{=`QuxeL{2em_Iyl?si#!C-kWWWw#a3_syuM4@2@BtIuW~XS9FID1hU>sLCGFaQ5-n@=^PBkDDW{dm+Hv~lu"
    "nmH1C=?o<EV5ZY4A$&RDtpKFDi=b*=D_wwQoSBwgZ;yVS&di0q?8@OuZ06#q`6ji*Q8Z&Tz8AmJ4Ul1qmlzz9eJ(1f`|P<Wnhe-+"
    "!R(BZ8cCIGG8abMcv*L`HQZ<h&otdAQyy-Wt|{$P2@6bPja^exn;M{WshQzu8Y!)KSG$vxxp0Pz6O%3=Oyb=)5M&mIk1#C|HDkIO"
    ">b97&W@vyw5Cpx2WAK1vTh^<Zg&{ZaQZ+9{ij_%Y6ST6FT`A&BQ)^uc-6j*4cBAcIvCs?}a82#n*zJ)&82o}_4pa7h`PS@Xn-j=g"
    "JrynQKtrIotH{eKCTr9*fu$I50CT5yXy%jlu>`IurY?4liL}3Pqi11Ie1bT0-<>>^g$hSblgVtFT|iNqj+kJjtIvk%VomWQ%}QPF"
    "^?(*pJ_u|mT{E~XnZy9Xz?E|qEvmtk5Esy)L+Vle_*84zj$&AiTnaT`oCMG%kx8-8cM4>Q5`h9t5;sI6OJVnfWF-^F+(odknHf@="
    "lZoa6niNTdv?|f{NfRT=J*j$<=UPqK%Z>@80YV`hX;tbcdOAR?SzJmy_KM5y6;9*yBh{k#c*#*NWyu%$0ub6lcmwv5xrI<LFqgcD"
    "Q@QupRw5j*8i<D$nyjkEASqxMhzJ}VnM9$~B0L|4oks+e(ZTiw8=GJ@Xj7SX=1&YP7>Wl2=+WW7AeY%xW74oAy_9qiV1zcFw)r&!"
    "`tqV#0I;Gv+$vxKAawAu05g2|Ql3Zkop;pav0!LM;;{?|o1dSa;YKh%6l}N5&fbodadg9!cE6JsxD!c^%7g%KLej*H3!z8dGWs?7"
    ";2*g;3Q5=!3eZjAGT2C(uG8Q}ar<Od)N2A}W!MKONL*pRMPh|c5K7t-3%GibU2G?-&y?k!<3mr*7(KIs_Gk7FGESsYcyf?06d&T{"
    "psb=%@yf@=Al!NtqYFQ$zz7!#!4{QGnyRoU*iySZBxcnC)bSy>z%Kuc)i4`qs&CI`FEW*%=yG~ux?21J9+ArFBy@q4#ts_~PIFgR"
    "M!}TOuU%Dsg%L=TmC{1yc9iJO6in4fN&5agKYsv-GMJHg7J3F2nK_{rGFh}$;sg!*la}FM?CB^6aInC9l3sRMm>s4MWOj}6QU||b"
    "U9wvD2%>2q!Ja{_K+Y8=<gLMTvrii|SC@RNDNA`4WF^2Y;T)a5tv!1}2tS}UShV$X9!(dP@miw1gxSOH0R~CaV*U9IP;W*VLBW}P"
    "E;(hCgdmB4h#FzV^6)}}PyCosH~ciLr!*Kh_4W}|l3}qYwRh88dL>i=9GDy^W&<;)cro&L^bDAD>Q#kGi>V7OAYgiX1}Fjqm7sH>"
    "=w7f~oeas+poV=kr`g!vQbcfQk21;IcSS6eP+>*cY5*fdQw6gQ4|}uxvvYFU-`fu+HBpNusXv|1NVK}ih|?0%DF-xqQQ%gvKjsvb"
    "%3b8e)Qt^7C5>D}GCWBpBssNBqkYE3na49rNOH4~G$B4RNNh-BsisPwStD6i^dU@gwAv7Qn57_UCvUiE1p^{;OlBgW#bAWr?mLN1"
    "sC!7oi-wJn^|qAC!6#<g3>jIY>uSARsqLE=%30!-#mrX4-!?>!>}-4DVBAhH>I}-_65U#*wVbMXo!x%jw}6O-HfuAF^J|WLZF}_v"
    "#mV=l_*(hHmsdsLw|&1#a>nxF<kVukZsOzYqR>`kEe>X1-6OU)Uw<{7qkWu37QW62W?509!jvlJ?D@bnTppJ7IjQ~GYW#?|`Q7d0"
    "=}xNWOQ#OCt9UC#F)OOQC4y#OqtL`jT>Qz{GJbZfNRqy$yw3ZQ;Cxs%eL=6UfnFk=F51G-Mb7EOdfV6PiW<7lv$#v!Y_{keA?j_1"
    ">bW|>y%QGtCK{*ZbRtCGUfRWrUA6OTh&@xhkvA<~d)OcONQ_;JG2Y?6E^m`Ii_O)g>ANVTiejg@Z}D3qqjs|KeKwG9F+6YI-03?g"
    "q^9dyoi@*cU3mOOBizm!jHM+3D;>(`EQ(8KGjzs&->$Gk4lT;(rt|Ur*k{{<PO2Qeo7x3--(Mr9=zWpr?`u;52m53L=UsyNjV0TE"
    "RFunCALg@EdrIxrJnHFN#+|e|i&s>Pm2;il*X7uNA^B~mx)jZ)xHPAj9Q!`2HpkiB*|eN)Xp4>3^3;5mCY+5^^;!w3tu$IP?@KKZ"
    "A=^cKd13XNIz_DMB>4N<{L@5*?VA{Dx|mD-3}0VsD!D?#`;<`p@v8E7FZi*Q<*e_zcKG-r(|m2NX%`_lMCfNf%@D7ruL1C7r(Hr{"
    "qG)xN;Ioq^`C7S)uzC7kIPGGe{g{R=1#a!qw014RKK!C0<@5#c#aTRuFGDK2yzOj+KWx^;IYVVWYdTwbi|hJ}WruY?EaZH1-{C8o"
    "`3k426NmebSl>`8{d6j9ku&@9_UXGJ=Ec-3Q|PO}T048S)i)!$(RCKm<bB9+S3h*3)A?{Evh0k@BFXku7TI?vv_r?6wP^uXa8ZkL"
    "W#=LNZ`t>Nwt0Bqees{Kmvo-o;!N`UVKwx4CdvAx9cV7b{Y;Gg&BaN+;<RXk(pjG}wEe>=)3Yz-aSnSqoT?>8Qyj}(%VnI9^`d7l"
    "^N<VQ7xcD%Ej61?#k}u}6`X3>SN<jUWxgJLJ9)KuotKD;efQz;)fOTa7OC-BAs}H*-xnte=VKp4#p~<P-n`l`P3D*E<(EY{o#a|>"
    "q=}(F(`Y46vz-R{a<W-$&HY-s;2Y%1KFa{6j9hbUvJR>EI2)>p2!dxn`z(A*>J&@4Z#t}!l`oca_ceTTvS^9BE`O<K)w{bQ$-`I0"
    "isZe>{mGKvbrY)Ho0Rr-qUQ1D?S8T7{e>u9gz0|4wNTQ9=l8fC%5dNF?#%4_TBKIA(QD~8&w6gQZ#3pkorQC&Ut5fQ$*A@%G|8JK"
    "kk=mj-VdYm)?(Ma&w@JN2r#r-_+blBzBULAS(@g~ZfUh&u7~Z~vFMg>D)j=H>7~JZeOKRIlJm<RJl)CIeWjt0WL}4?-qCY9?pn0="
    "zOQ2VwNB^KFKsz&=?+w~woI*Z*2@hEqD)`xq4_M)T{|VVEXj0VyAJ#H;bZTI4}R&Cd~wv2S{8pGXI($b%e84>Xtk0u4+oES?FXq&"
    ">h61Me1V#vz?b&Cf7pX(ZTdNAa@>~%xLkc@z@fhvIGOD*sLy<D;1%P#Z)tG5*5>g-P5?f2b-M_#v$jS10tXRc&wW_KS3i5>rf*a|"
    "P;|P$d}W=h+Bi5u4W<ITLX*xS?mLf{f}<u-xwXwtt6a*Frf))PzJ_jnR58EkcJ3Q2&ep^7prd`d-SibSz5-zTVi?I*Fw^%UxMQdy"
    "@y^#4L|^_foU~gPwP~$Z_oZ~Qyz@MdmX|rWcNae{bf9Rj=*l{7@wGv|`c$aOw=c;ZHQ#3GE1Yy_`&txPb<I~li%c(U*)K`vw-?Io"
    "S1xydZE;fZ3ymP}%jC*gzo6|jYn_cfzF$FBYU_fWEpU#D<WGFHmhU_r>1^K9h5^?dUxVR`Rhl$hJy60>=>#m>^;H*F+ZOM;0fyEw"
    "%zYNh-hsLdrreX<lrP=RXPtEJXXkU);$7cDYp2rZ!*0Iu`a(I5;uVc-Z-XIF`SIcTT9S4x4j?h1SlL&J`|=;1{cv}D;&a@))_k~L"
    "`p%i6B|qbUn5o4@_3ZPMBbt|KoN{kXi;1iA-S2BNg)c9btE;jUoX6QUSrtpKa^FaPB-hf}q}uXXBQWZTseJGDdcNVXtvB{(e>iaD"
    "g8Ry;^5DRg7+U45{&9Vqz5x2#TQRSVx~@3evGqL5k+yH0@vXBu1}*Pdy7&&om**yYgUnf+yR>N`?-NcQ+jzuF7oIkAR>3fdt1A4|"
    "3Pde19iB(=Ep(+FpCgncfVC7*BHnhkL(lhiM*cA{BoBUVQ;|NNRGX(5vI}=BnRfPiJyJfu*wWy$OT{-D?`!X{uy)f5k!z<pfKyIc"
    "=*U&I2qL->_59L9+NV0q_w_0FwHF=``9?H>M_rlXha*V4FBrLnNF5Kc%tB{#b{$^E@~QX!K!WX^Xs0+ncZXBNOOhR5j!WmNL-cjF"
    "(fRH;Pr~^|*db+gkaHs9au(Hecjmgq$_BXu-wuU**M;0fR|wLT4w36=0trRtZR=(@viDHutg4hsu5`9Fk8)&sG*q5@>;t5HJFh$P"
    "SC_okk9hFcS0CnklFhfVF84t5+WRrLM?N{9O>|RBH?lj{a)O<c%)HWHa~>d6<+Y1I{<!>-JKeKjMQcHPwTn>US(bZNFKNS0l@lIX"
    "jC$pH?<;|Pak9fsU%k@C!9!WDx+~$e+Sy?$v36H{zxpk`#6&Ma<(C4-vt({vOQ^Qux`Tn-lb?O3ilRM(+Z9J6EeTgURGRPL@)cdu"
    ">UNf$`qKBIjX_&>u+9gkI+SozU)kCH-le=lk&17by7Fu;Y{KrEu648b)!ec?+70BpY37mZedX!N0O*)>t+zzH-Bn#F%)2P-ABN~>"
    "_f(eGxi%nbrRkPUm$LanINy)tOLMbtGm>@N<ARsv?56XL&`0;i!#?+^m6S#9RnhrU6yi&9bSHcnZ{G(t_I4%s+NH26UVtk-+PQC^"
    "EA^oB*-x@!N&5LN$2pFzY=XE$vb?SLmZLo^djFs(9SHeOIp3=7$sBj(`|RGGzVt_zx6ZTCeai?IAvpK;TkC{}bhBxv?rLY#dv?@w"
    "az1Nan;x%)b&A@Xpuf=4J~&{@klg*f7njOG6z;EPKXGTduk~xf;#Ep_?4B!V@_pS3qaLkGdYrNxPX+qH+Kz8adUD5eIT<3AB=FJW"
    "Y%TWegfBN9e&5?!^);nqQ_y<|0?M0rcg_O%+t-vUIC1#wtIeizNlWNJd+E9ocJdmk9c?9iiey-nqw-wI6>isjLdH=}%A=)I&^fzb"
    "J#;u*wgpCKdt4){PikaGluzaO<s_T*v1=cnuP66~kq2fLnY%KNXYu{y;}Y=+%ypyhxyf12qA2-n#d+W&;qm?uq<fY!_iL9qIk0r@"
    "wb#=6xbM#<5$Xc>)#RSS*a~KSS!BL4mNh?kaSsW+a3MXHzv}0PXQeaz+DkqEq^)!?v`-bWDhbnFLr=lX3uW$n&d%3sGn^+fro70|"
    "?OF4Ljk{dXT}ixl>McB0J%Fj7ow+5Q%kHbmtNfDcw!WaN%guT*!mDk*AKn3}wi*uko0_huC;M8senjfx(p4Ugkvu~8<<Y)7e!U^d"
    "4}&2`l~++mvLsh|azQRCWiV%c*t)q7`lxciUVJ<Tu^wl!uAGI4$-TTYPi=Dgnl;abNL8z6(APuhqH15Eyp!*s^^Lj8yXAiBv!0?D"
    "zUs5zP6EgmcGh~9%XS^hY{$mBN4mDk9qHxg0{kMTe1Pb&87(%W#b&hFj24^GzPuSNpXu&Twi%6y+5MVPjLm4V87(%W#b&hFj24^G"
    "KJ{iaMuP2ZVOBA{(k!F4eANESZbqx{+i83WvYQM`gGRwpd5v^3HlzL7&1hWlt*BJw7mSsg#bS00ZyuY`Vl&zso6+v6j98BLW0s@6"
    "LmMC4(PBH=58RH%oGv?zm^C%6-C{F^kB1NSeYT?kSjp$X83Q{cw;2+^8QalfJ6dc<i|uGX!^uHnmxP&`Tp27z3~VpzYOx&cH(ZV;"
    "vM`mNmiQ?k=OG<b9wGJEkoL=ONE2N!<e0t2hP2p_78}xHL)ve<Ax*c7b!P*B6C2WELt1P|`}P~s4(k>RE$YMGrr3}c8`8e%hP0$>"
    "nnc7YgF+u2&o!{ExqWd%nhBkcAV%<^<A(W-zQo#po(*Y5?Vk256wAKLiZu9E2VGAv?@{g@a6M8iQXgHcNc+iGq%{^Ypp{jmx)!C2"
    "<Cu+4_Btz8q&@G3{zePZSk#qh=ai#@$e%lrsbjO&X2pWEYe5=G1p8cli|hCISdfOhQd@ZOr{^-_07@>OdO@0eKM^`?=BB86Gy8Kb"
    "E6_re*pC+b(R@D|x768eVG9R=EJ%_^A3w!@G@y8ap4L>i(t-rdtG&(swENK>VI{kClz(y)F)LUjmZN>6<!HXjqtgUSlmj&`F<>)8"
    "Khh`Oj@Aj{@T$J;=lgF*!}7xpPooR`=>{OkmkzcjmGvFBqh&~omxkwt#Q*zjM>BK4<+IDur`qPp2?%NBv0^(K#B3~TVM~Kua1G)#"
    "nyL~jp|qIc*Vv9`XEexIt=NwC!?vSo_2gi`g%*n`0MVKZ`=C{s7OkYpbVMfx(acsDpk#Ipy80E{(SD}wXh-83ww$g#k{d;`j@4)%"
    "S&hcPZDB95y(-&gfDv{N%H5yDYP4^)8ZB!mpJ6QW7|UZS2Dp{Siq&Yb8ZB0%#cH%zjTWoXVl`T<MvK*Gu^KH_qs3~p-<Zd21&>+q"
    "m<5kn@R$XUS@4(zk6G}T1&>+qm<5kn@R$XUS@4(zk6G}T1&>+qm<5kn@R)rH9y7Y~$eA;m0={j4S9Ml0(H=Zz!DALYX2D|?JZ8aT"
    "7CdIbV-`GS!DALYX2D|?JZ8aT7CdIbWA@7RqFalR;7&h)hNd(R3Do`_dCamsm@;H-P=I2_I%}4NX1(As3m&uJF$*5EujMhbdxoo)"
    "!(~Wnq7|k_q}lBSg3m1Y%!1D>_{@UOEcncV&n)=N{t%xT7+I6Tohd_m7rX+QQmR}Md+?bBpIPvk1)o{)nFXKOPr_%mAVSC`_{=^t"
    "pP7ODJc7^c6+Sc2*uX|H$%Ilur2~JM{oM*av*0reKC|F63qG^pGYdYm;4=$8v*0reKC|F63qG^pGYdYm;4=$8v*0reKC|F63qG^p"
    "GYdYm;4=$8vu{5<l1W3W(at^|ts2z)cQBd-quGyQG^3K7=+-rb8qDE=0-25cr5Vi%6TF?03MpJu&8)0PFq-{%Ml&+%WF+!d&#Fm3"
    "7|nvw>~~-^Q_}?*U>=S%DSnm=_GAbpr(iVu1dL|N-xK!PI|ifKr)4zrPUuNu+uoeHK2R0IYk!u}jI6nR5NZYrH|e-w-lnKaGX<ep"
    "5Sj&{SrD3iVnQ?e=5`N4vmi7JLbD(=`;`dI?9D5)ATtM{SrD52#e`-IWl{AGLbD(=`^<!9_9oTSsX=J=n-iMZJM5_<6q%mRoGqh0"
    "@G&jIl^`_x)P!aboMaI+`OrQ?FLbgL^#Of^&`gsF%wrNTLj5%P2mr^4dk#XgAT+~OHyECZD7xrepR}}?&~p%)1)*6GngyZRpCdG*"
    "F@UjI-V^iA7<m_q1+bIBiEmD5M!!zMhi!G$7iKN?=jJp6$I)#fk^m7%*%3@oU~rlRr`advG!x&}76}W(j)rSAm5s6T*>_PoF{eVo"
    "10z_~b;q<;b($%Yzd2$0uOK=RwNAqdQ0VDp{b*J*CZW|z$jF<0*aC^;fE5B2O+j$>y$H_4lf*0<w_{MoB-(8$2+o4w?6)B}Q?rbc"
    "tx!iap`X?f7C?0czu8aEZ>Gs6hCR)MK{911qd+UseolTfla%=p!0%toZ$>sDF<xx3O(E~3qB1T&EAbcnX2Eavd-Iz;O-OHO0f@mC"
    "Wu7!w3%0ZGz;=dA&GOsvTbw7z6NG1f9pM>_+0>mt0idc4L@`xpP!E(KJPX3JAUq4gvmiVR!m}Ve3&OJ?JPX3JAUq4gvmiVR!m}Ve"
    "`(cD<b{rWMH`^10XF+)ODG1N#i%Os$PvX<iWGL+yCp^Qa(*sf7C1nc2vu`<E@(d;H*GE!=?CdWlJ7d<K!SP>@?9AR!mD<Ai|D+yM"
    "7@rTavmiVB-ehO?SCdXK5@h5725m@+5`yh4*v^9OEZELIH`^Im$t7&`r`gUJ=$*j-Ok;t8Cfe<XS~60wodw%ju$=|l*|#_uhDa<R"
    "qFIX49mN!ioc4$FH=sLXz@H*{He-+xE__O~TNS2LNeu<vS<s#R#dK$M-3kksJ_g-c(4D<OcgA=e-LMSfE%iSK-C59`1>ITDodw-l"
    "(47U{*_(7{R2=Eo?;@EXyl2dh*%+8R{yMrdUP63Lg^G2}L3j2O(Vdw}!TMk_nL&5<J?PGu+9&TzBP)%!P{yPZbZ5Ui-PzFWO2&sT"
    "mF>juOrJC2`DAowex=gXF-#J0^h+?M&iKX(wzFV63%0Z0fbEQVOh|8_)1e=D)Sx;Gs<WUv3#zjpNp)r_o~p=|8nx*1S5uwgK<U{W"
    ">LR01$5aXOfInxC&q;Mgz}o3N#fw{5+L=e4>QWg&brw`-L3Q@SsLq&EU-Yn#BD-ME4{sU0qN@ef*-uGzM){LLbF*ey7kiUz-%GQ="
    "pNZ{^X?;8k?fs-c1QE=C6^*F>#B66IxtYKnXdnfxpg8;d6ldTyz&-<)W?Mu#H2xBbv&x(p$4!3U{G)Px6Ko>Zi=a6Bc`42cf=Ga7"
    "ZlY;UuOizBinE|N3yQO#I17ripg0SPv!FN&inE|N3yQO#I17ripg0SPv!FN&inE|N3yQPfjN%NNKnkPtIfCLWD9(c7EGW)`;w&i6"
    "g5oSF&Vu4BD9(c7EGW)ir#K^dIn@+bg5oSF&Vu6X(@~s}s9L0StLkyznc~dc1Ie?77%5rPM6et^2gO-XoCU>MP@DzDSx}q>#aU3C"
    "1;trVoP83Cv&Tb+L3I{XXF+uqRA)hT_D!hH7+WA--(qB<^CgkwqFB$QE7Sv@m+R~gm-B<?>__vQRTPen#VL?W8<;7QsI=^!{&Fm5"
    "8isD5+EUe((3zKKR<vTRTd<r3%h`8jIg_h~8i&TnU^xqxvtT(3ma||v3zoBBIr}=6Gei4o70G~FP2Mp|Q&GjzKFD&$vyIljn&s?_"
    "yBb;_!E*L4%Nc{TRH#!4ma`wta`s}%*NjS1vM2}b*)!TRLS-L8X+e7yv}ZpX?b$UoAIxXLeD;T#&&a_r&r699lsCZBqC{AZE`s?i"
    "n9qXwESS%N`7D^vg83|%&w}|Zn9qXwESS%N`7D^vg83|%&w}|Zn9qXwESS%N`7D^vg83|%&w}~vH)1{`AxCq_ph<1gD`oeDy3!O}"
    "3Ffn4J`3ivU_J}xvtT|8=Cfcv3+A(6J`3iv-+=jy?oOt0Ga&`B5%V#f9DFdJ1@qaDWIoevqy2Tv;64lPv*14aVccin%EGyjkKCG*"
    "r;U}ViRua0;64lPv+uxtR?uYT8tp|2BtgM_7TjmSeHPqj!F?9oXTg0I+-Jdk7TjmSeHPqj!F?9oXFnhJ8B_Gs+h}W}lW7rfmloV-"
    "!F?9oXTg2;DY(zNd=rcrbf$v;xEVB!F=HFtXTJ;gnc*6W2b_eSH!1(9VPWyE1ov5Rp9S~XXW>43p2M;CrxL@J*&6-*02dm`1GBy4"
    "u?7qzb`iU@b!g%_xX`{o7aBb*H2b2z1E0Xq4b$DsjfwpyxX^+NEx6Ev3oW?Nf(tFU(1HssxX^+NEx6Ev3oW?Nf(tFU(1HssxX^+N"
    "Ex6Ev3oW?Nf(tFU(1Hu?qg-hCo=%{<l(N<kd~l%!7g}(k1s7Uyp?y{^G_omTI-sybzQoKJ)yx)LXu*XRTxh>17n(gLwF;ls5O0w}"
    "HQGRe3oW?Nf(tFU(1HssxX^+NEx6Ev3oW?Nf(tFU(0*YqwC`->f(tFU(1HssxX?Za7n(uTqH$7ts%eT*RPk8Bg%(_B!G-qoaG{CJ"
    "gwdDG^mo#&6zB!o1{Ydzp#>LOaG?bkT5zES7uvVsLStNG1{d0I!G(5UHsj~|qR{O!eAq3x(1Hu?m*qmES<dckVVs(X71+@=+G_$}"
    "o<F$If(z}}=Rza9MQ#$*iCjp>1Q%Lxp?!o4P2OeV$(ga(Dt0d2wBSPf9l6jLzY^gQ*O~b`Xdm*rwD%X_LVIXjXu*aSY-quT7Hnw2"
    "h8ApS!G;!WXu*aSY-rAghF+4D!8QQnMMG11_4f!iv|vLEHnd<v3pTW1Lkl*vU_%Qwv|vLEHnd<v3pTW1Lkl*vU_%Qwv|vLEHniWC"
    "4UHstBA)1Eeds}M+D+`{AsEqu5iJ<ef)Onk(Si{z7}0_eEf~>$Sw=Ku3mpzU#e;^cDu$6@L<>f=U_|>QjA&WTn?YyMkx;y+)yQtk"
    "3P!YGL<>f=U_=W>wBMEyjmbNTs_H>5GZ@i=5iJ<ef)Onk(Si{z7}0_eEf~=r7}20&$rsgDkfNzU9=3IAcqE(bRWwOt_xblEMH`xK"
    "vNz{m)3#>@*B;U25~OHBiWa13L5lV#Nzs_{DVi$#nMu(aUuH5TiK(ds!4lc<9i(W#EGgO>-P=Km_DhhWF-Z(T6j?EJ4bly|%jm9P"
    ";_<VRq80rQs$;4|0d>K^wSyGx+mWKFT*k<unmWzRgMqs)UNEBtGuki0jD~lG62x>UQy^VZly)(rZMQ5`;u)tkEop@6eE48S3ud%n"
    "Mhj-NU`7jOv|vUHX0%{N3ud%nMhj-NU`7jOv|vUHX0%{N3ud%nMhj-NU`7jOv|vUHX0%{N3ud%nMhj-NU`Bh38O<cgJc3YVCV;06"
    "f}%?gX0%_98I1{}nbjFv=!7Il<<0_|zYjASP>pmEJ&#oI=m8_TOEs9$f*CEC(SjN6^NotrGE5zLQ1s9kCFqCoGTP;83ud%nMhj-N"
    "U`7jOv|vUHX0%{N3ud%Gi#sSgt9v1s(SjN6&-f!%GJ_c{n9;r$GaBhNx;lyA>9W(T3SH?r1v6SOqXjcsFrx)CS}>ypGg>gC1v6SO"
    "qXjcsFrx)CS}>ypGumIyjHX8M;!kg26#50)dw&XMG;)scWno~QUV!lrJAZRo!HgEnXu*sY%xJ$2GumMC!v`h-FrXQRRq59ZX0%{N"
    "3ud%nM*CHn(H`Y;?EOix5~x%03TCulg&7Ue;+i475Gx0aQweUDCIj-VsnM=B1Y#bCrOf!$)Pf-`7}A0v?b|V=(E`nHsRoiEdPu>L"
    "77S^@kQNMS!H^aVX}=ajnk)rz4RI1dIR$M#T`;5tLs~GT{X`6DgvXV?FsDumgJKwSXZ9frAT$`#f+6kqU`Xr1kQNMS!H^aVX&+-q"
    "Gg(3^Vvkur7em^cLJfwrU!5V18Xgic{6L)5Kv@<2{c9M~$TgAAFay!+cVkGCW#5YXgCXrl4&r^_vU~+c8n|&n^!39y(#VIYh?Sax"
    "4|f1EJfEH;4W%*9^9ymL5uBSS$)>BKL7th=p6odq_o+tkKFp6MVz)_`4$ZyDMNupTkrMo9-<}_B($q_r1J7jd+?1Agf`IRgAc7w4"
    "Gt;Ae4l1Xwy)yP(FnpQU(~vyP6f~|@A=xp;kLE^u&npEr+UwM4pmB|RGSBhWxqJg^G#+$hRW?imYGt_7lxC?F@Lg&&jg9A|0g_Kb"
    "jW#XPf>PZSjvSmpO#{1hHxt8sYv_Q(Ey|LXnM9vMC6qvsY-szl)M)l?@;Q~33(j!R!>_VwrTc9KH`-qwSN-(dXg~eQ{3_IFpZVne"
    "LT)rd<~l#hjYevg`9CH)l*y%PN``KiXWVE%6c7FwW;A*usk+<UVU)R%HcwN<l@D9KNAt#CuzbOZ_FeqY&%}wQF&uTi>^mpgpvhn}"
    "JFrQ11}EBAaH7%DI)}5p{6J2$b39OBsriO+tg30%@=J4~eQQkjYjL7|Qb_)zInm&sDDE#vk3UWAeVhvoQYCvJI=9sg)gV-@DY(%7"
    "G#46|W;{vs{ajpVjOsG5)^(*j$^6b|mVX_8#q~Ok4@?Qsu_k_ozW-7#w5dkG)uAw$`#mnS2lgMLvTit1Er&^6zFX`vn_e$Nz>Et_"
    "aVkyNAnFIW&>oR#ELxLrnWjr(`)P2YF~HI!_sWn6Q?DA%t@)dBp%u-b!T?f#7cMlXZlbMx+SQrN>Zr_VKCV}9@_xj@p=M|%T?YA5"
    "@&F&9LNlyC#X$%G38_EYhcjKhRox3;q(Y;;fG+LCEGM%Yg(mV%q_^L>bA^`GYO)vGM-?;5qWt~Nz55e%Xpb!Bm)X#+cF{jVg?2~@"
    "8AMp>qp$D=Qj*+=_mfhg{jgl%cP2r*ruG?pX>c?FKIt>(I#Osbg99M|T{bXs(E)FWhfe59Z(La~S%ot7x>cCkwX^))SkRskto#Wc"
    "G;v{>`)xv+pgr2{>2KeBxBWIeXy}n<09t*W2aWa=D%?Io{wwgHIlV)t&S-LjYMCByO@MKQm@5TZFnng<MI=Lnv}CSJ`)VGvuelm;"
    "@t|cjqsuKP28oIR*?#7o-s3?7x$qLuJva%VU1dx+ovb*;4-=t@ny6{8)V!yCgYfH4P4u0J(4G?$*)Md6E@}{=eFq{mkB1o1??l2("
    "CZ?jHfFDVO_J*6#{H(o8)<MIpK#P~|!ka{B7ai16OL}&y0U~`yfMz`@95UiW7uski&@Ij;!W6Ou_8*W@CGn#HK~269mTD0GiRFP&"
    ")1Jm;VIe1j<L}d;b#VbR*T*CZU9W|dDvZHv)bdqKXqV|}P)Ae3v#0s1>CePB2Ok0?u;?Q92zD$!-dO2l^k;V)Gc?@_p%HdZd`w@U"
    "KYMCq7^7ykqf-f9U&(%^($_3L`j(s`nz+<H#QG@v*(>JcPqClD!6m9H)*92>QdOR^tJfIM|0w$zCV&u&4R)pyO@jv-JADj+YF1oD"
    "cf8qq7@)of``Hr<V&ck*MgB1HnMlOoA0D5M`0T-I7q3xqi3gF4kD`1J;<E`ug~2r@r<ie0(C226LA)eBQ&Wt3$UBVz8_Epdoy%A`"
    "iMo5;@w*V6i3El`!xRxxhU181fJooTxqc?1GttFxK9v?yO(wD$D?e6WgI@3wJS8@B$=P2#CN>i_Jg|kvP=j$v%m-q<k-hkdiOnw5"
    "(3IgY4HWxNJ1jKsvYKHX8~#6ijMeN?y7fmn&Ah^6qNNTr0XGbJ6>6<qX!`}SCRz2r%<RgbN<?jHpkd<)0T+0FK>tMy(dug7p3+S8"
    "%Z&0cL_#C_dXvlS@qj&?0#$v@)&0P8TC;mk&9~q*bDRo^g_tcD>~5@eM{wzTa+*C*=}~bISq5v1ySu($kJb!YF4DM39A>E2Ea}hD"
    "nicJATVmrTa}S@#p<#TJ)=Vx#1YZ!E3?C`~ltgAsN!gz;cb93yR|@2N5t-qvHQI`wC{(!M8Zn=gMthCOOrx<>I4A1-wJc^#lTc9W"
    "=wqi*r-^YRSj_$aiy8O>8@T~9jBA)PW@s#tb6vq=7A$5zH;b8a3QI&!3fSzSHHzPUMHVxjgoRF`hG=9dvePLsaQwTnn6W;a%r%5#"
    "OHKfIUV_CeSj>XO?5AQen_>sEhaY4^uv(Lb;B_%k2a8#-nEl!;X5tN@q7p1-!D1FHX2D_>EM~!C7A$7LV)i3h%rcYFhL|y2<bZ<3"
    "ELhBf#q3Y8m{C(MG)7Z;HZj>BWg*32F$)&6U@;38vtTj%kt}9CtA{#R%!0)%Sj>J9iy7$@Ccl`pqoF~gL3R;>#VlCNg2gOY%!0)%"
    "Sj>XOELhBf#q7JXm{I?w?S$#BrT*usH~*bj%*263uOMBqSq%i{3P-S*1&dj*n0<E^GiYOISfq821{u?~3FAkwm<5a3*IchjvO8GJ"
    "g2gOY%>F2g8SUQ8SQ$udYPGN<rt27|8!TqOH;Wl_Xn9kQH80KJ5qHsEj4Se;smw4@sRxx=P?-gl+3!GQMuWK>w_%ISWGr*mn`yie"
    "RAxbC7F1^6lFF>&drDB51(n$^O=TuVBu37-5=^aW5;Of7Dl<Yd8r8U%Fl!XphiJGZfBq+_%rabBdP<-xH7gQq1R5CC6;x(HW%l({"
    "W+LTaf_TBL0+R*|OBDjIA3|lem}j+Xf@4o?k10$MaYjL97F1?IW%d(MnUTrZY!`(U1pXU)Pbj9LK?*9fpfU?8v!8^@tik^-Du<vl"
    "3o5gqG7BoRpfU?8v!F5yDzl(6`zff*NaZ6r3V2uxbJ!asx=7+<&x6S<n9PF7ESSuK$t;-6g2^nH%!0`*n9RO4lNnXr986}xWEM<j"
    "!DRLgn9LS$XMbjrCe*JK=k3r+`K}Y)KP8jd&T9peSumLelUXpC{Rk#AI|<UU2~{;$XP|N+ShCWa)}vrD`^lNii0iuwW`;KFy#t%c"
    "XqElwGco}Bt1_7xnilC8D@|#!q*H|<iciL527_QBW--5D7l)>2`VP6kwf$)(vn=OYG`OFb)Sa5PWa1Dw8BAuuWEM<j!DJRpX2E0@"
    "OlHAk7EETrWEM<j!DRNs(?`K%7EER@napUYsv5!wCbM8N`<6^*iO#6ba3jM;=BEr3Pm#Sddz3!|m6_O}iqtDJI5B2WnSDDdGiDl~"
    "`M}_A4MGsVs=o%GSw0n&8Jq=bfBO}w%*uiqNc;ndt~WEj&BrN;W!CrMGNawepft!9n5Pc&LbjOhyt;$UEZEF`BQ`T{>Y@{s>hDg$"
    "W)^H_--OMqF?&m=Tql}i0+qoMM*G{%`~(xV^aG1Kz>L0Hv6&ndrNb}9W=6LfvkR3WfQnAhK7@Yl6oh6!n9z)tL3=Bvs7>2v`yC0*"
    "APm~_!S?3`u7J&~1`W=l)A|}hvok}-pb%|an=W()+8|DNN^I7^$?p)G(b{jKz|}S`Gg-d`GlH{31gqKiVl`8wOzm$n>b7AH%g`w#"
    "QMLr9S#X;Dtej?p6prX%i1MM*O0Y!zSxz%o+NoT#T#X_W`lM+oG8IAJ%mkPXW7I=@9QKd|voyty&%<f<WG;3nwWC0PimW9l&VCk("
    "vnrYp8dbO#9cn2^FGf(D1;trVoc%D0v&|%jChIq7mqO0xrZ}?;GRP|fVmtG##2vCl-<jpCb8wV&iB!7yZ-V74Sk8jwELhHh<t$jv"
    "g5@k&&VuDESk8jwELhHh<t$jvg5@k&&VuDESk8jwELhHh<t$jvg5@k&&VuDESk8jwELhHh<t$jvg5~UIWjPzCwELY{&I&k~j)H}5"
    "kbGu7lqRwkEN8)T7A$AMa`r7wW<mQvS&VWx99a!)ylB(@eOS&k%1A?K!9mYK!O9LY1<P5moP8^nv&o>#rt1tOLGx{}oCV8Su$%?U"
    "8OO62112lUuvOLgX$h9IU^)A}Sk5N?hSB-)q9r0&&VuDESk8jwELhHh<t$jvg5@k&&VuDESk8jwELhHh<?K7LoH2(ovX)F0iU+Vq"
    "6vC>YI17ripM&D85&;n5mtTwGOb!^96$qF#Bn+X_R@_aVE-21^2*sIvDfAn(VOPyN*`t{1dTH_Zr8vvt87M%5AUgZ;L}w%zHt-SV"
    "Q8$-mK{8~Q-WguL#B)ZKhN&#^)MR=<N&e9aG}HkfJZGPQ=S;K7Qx20z1SHI)l%b+IAG-5C2iX}(FgpSth*4&ii9zP#Mh~*HAUg}P"
    "v!9;qj1&Nk48VlRDZoj!DfnsxIoQsE?JU^Ng6%BW&VubM*v^9OEZEM1?d+#wJHtGXK~XNX(2tv(J#1%fGzhk{--qq&AOG+F57ic|"
    "zW"
)


def decode():
    return json.loads(zlib.decompress(base64.b85decode(CERTIFICATE_B85)))


def source_demand(k, A, m, cap, a, b, H):
    # Direct independent summation, rather than the search's quadratic formulas.
    return sum((H + 1 - t) * (m * A + a + 2 * b - (k - 1) * t) for t in range(a + b, cap + 1))


def charge(k, A, H, L, caps):
    B = charges(k, A, H, L)[2]
    value = H + B * sum(t * t for t in range(caps[0] + 1))
    for b, c in enumerate(caps[:-1]):
        C3, C2, _ = charges(k, A, H - b, L)
        t = c - b
        q = 1 + 2 * k * (t - 1)
        value += C3 * q**3 + C2 * t * q * q
    return value


def small_controls():
    from random import Random

    rng = Random(130813)
    checks = 0
    for _ in range(12):
        matrices = [[[rng.randrange(5) for _ in range(5)] for _ in range(3)] for _ in range(3)]
        weights, costs = [1, 2, 4], [1, 3, 2]
        loads = [0] * 5
        for weight in weights:
            for cost, mat in zip(costs, matrices):
                order = list(range(5))
                rng.shuffle(order)
                reduced, rank = nmod_mat([[row[j] for j in order] for row in mat], 5).rref()
                basis = [
                    order[next(j for j, x in enumerate(row) if x)]
                    for row in reduced.tolist()[:rank]
                ]
                assert kernel([[row[j] for j in basis] for row in mat], len(basis), 5)[0] == rank
                for j in basis:
                    loads[j] += weight * cost
        demand = [11 * x // 7 for x in loads]
        for mask in range(32):
            selected = [j for j in range(5) if (mask >> j) & 1]
            ranks = [
                kernel([[row[j] for j in selected] for row in mat], len(selected), 5)[0]
                for mat in matrices
            ]
            assert sum(demand[j] for j in selected) <= 11 * sum(c * r for c, r in zip(costs, ranks))
            checks += 1
    print(f"{checks} exhaustive small subset controls passed", flush=True)


def replay():
    data = decode()
    profile = PROFILES[0]
    assert profile["rate"] == 2
    assert profile["A"] == 739067953 and profile["H"] == 1077
    A, H, denominator = (data[k] for k in ("A", "H", "denominator"))
    current_A, current_L, current_H = CURRENT_PROFILES[0][:3]
    assert current_A == 739064229 and current_H == 1080
    assert A == current_A - 1 and H == current_H
    fs, caps, m, W, L = (profile[k] for k in ("fs", "cs", "m", "W", "L"))
    L = current_L
    assert L == 547008121 and len(set(caps)) == 1
    lowH = caps[0]
    support = sorted((a, b) for b, f in enumerate(fs) for a in range(f + 1))
    index = {q: j for j, q in enumerate(support)}
    weights, choices = data["weights"], data["choices"]
    assert len(weights) == len(choices) == 107
    assert all(isinstance(x, int) and x > 0 for x in weights)
    assert sum(weights) == denominator == 10**15
    for choice in choices:
        if "greedy" in choice:
            assert sorted(choice["greedy"]) == list(range(len(support)))
    positions = [
        {j: i for i, j in enumerate(c["greedy"])} if "greedy" in c else None for c in choices
    ]
    context = fmpz_mod_ctx(P)
    small = 2305843009213693951
    high_load = [0] * len(support)
    low_load = [0] * len(support)
    rank_sum = blocks = partial = witnesses = 0
    extra_low = extra_high = extra_rank = 0
    for t in range(caps[0] + 1):
        for z in range(W + m):
            low, high = max(W - z - t, 0), max(W + m - z - t, 0)
            cs = sorted(
                (t - a - b, a, b)
                for a, b in support
                if a + b <= t and max(W - z, 0) <= a + 2 * b <= W
            )
            mat = coefficients(t, cs, low, high)
            if not cs or not mat:
                if not cs and mat and t >= 11:
                    # The added pair can activate a previously empty source block.
                    delta = fmpz_mod_mat(
                        coefficients(t, [(t - 11, 3, 8)], low, high), context
                    ).rank()
                    assert delta in (0, 1)
                    extra_low += delta * (lowH + 1 - t)
                    extra_high += delta * (H + 1 - t)
                    extra_rank += delta
                continue
            indices = [index[a, b] for u, a, b in cs]
            R, rank = fmpz_mod_mat(mat, context).rref()
            rank_sum += rank
            blocks += 1
            assert 0 < rank <= len(cs)
            if t >= 11:
                extended = cs + [(t - 11, 3, 8)]
                larger = fmpz_mod_mat(coefficients(t, extended, low, high), context).rank()
                delta = larger - rank
                assert delta in (0, 1)
                extra_low += delta * (lowH + 1 - t)
                extra_high += delta * (H + 1 - t)
                extra_rank += delta
                # If rank increases, the new column extends EVERY checked old basis.
                # Otherwise retain the old independent set without that column.
            if rank == len(cs):
                for j in indices:
                    high_load[j] += denominator * (H + 1 - t)
                    low_load[j] += denominator * (lowH + 1 - t)
                continue
            # Use independent rows to reduce repeated basis tests to square determinants.
            big_rows = R.tolist()[:rank]
            small_R, small_rank = nmod_mat(mat, small).rref()
            assert small_rank == rank
            small_rows = small_R.tolist()[:rank]
            lookup = {j: i for i, j in enumerate(indices)}
            cache = set()
            for choice, weight, position in zip(choices, weights, positions):
                if position is None:
                    mask = choice["masks"][partial]
                    selected = [j for j in range(len(support)) if (mask >> j) & 1]
                    assert mask == sum(1 << j for j in selected)
                else:
                    order = sorted(range(len(indices)), key=lambda j: position[indices[j]])
                    M, r = nmod_mat([[row[j] for j in order] for row in small_rows], small).rref()
                    assert r == rank
                    selected = [
                        indices[order[next(j for j, x in enumerate(row) if x)]]
                        for row in M.tolist()[:rank]
                    ]
                selected = tuple(sorted(selected))
                assert len(set(selected)) == len(selected) == rank
                assert all(j in lookup for j in selected)
                if selected not in cache:
                    square = fmpz_mod_mat(
                        [[row[lookup[j]] for j in selected] for row in big_rows], context
                    )
                    assert square.det() != 0, (t, z, selected)
                    witnesses += 1
                    cache.add(selected)
                for j in selected:
                    high_load[j] += weight * (H + 1 - t)
                    low_load[j] += weight * (lowH + 1 - t)
            partial += 1
        if t % 10 == 0:
            print(f"grade {t}: {blocks} blocks, {witnesses} distinct BLS bases", flush=True)
    assert rank_sum == profile["rank"] == 75223
    assert blocks == 1974 and partial == 871
    for choice in choices:
        if "masks" in choice:
            assert len(choice["masks"]) == partial
    k = N // 2
    high_demand = [source_demand(k, A, m, caps[b], a, b, H) for a, b in support]
    low_demand = [source_demand(k, A, m, caps[b], a, b, lowH) for a, b in support]
    high_margins = [N * l - denominator * d for l, d in zip(high_load, high_demand)]
    low_margins = [N * l - denominator * d for l, d in zip(low_load, low_demand)]
    assert min(high_margins) == data["min_margin"] > 0
    assert min(low_margins) >= 0
    print(f"Core endpoint numerators: {min(low_margins)}, {min(high_margins)}", flush=True)
    assert charge(k, A, H, L, caps) <= BUDGET < charge(k, A, H + 1, L, caps)
    admissible = {(a, b) for b in range(9) for a in range(W - 2 * b + 1)}
    assert admissible - set(support) == {(3, 8)} and len(admissible) == 108
    extra_margins = [
        N * load - source_demand(k, A, m, 61, 3, 8, height)
        for load, height in [(extra_low, lowH), (extra_high, H)]
    ]
    assert extra_rank == 661 and min(extra_margins) > 0, (extra_rank, extra_margins)
    print(
        f"PASS: {witnesses} distinct bases over BLS; 108 admissible classes; "
        f"{2**108} subsets covered"
    )
    print(f"Boundary pair (3,8): extra rank {extra_rank}; endpoint margins {extra_margins}")
    print(
        f"A={A}; H interval [{lowH},{H}]; exact minimum coverage numerators "
        f"{min(low_margins)} and {min(high_margins)}; denominator {denominator}"
    )
    print(f"H+1 charge {charge(k, A, H + 1, L, caps)} exceeds budget {BUDGET}")
    print(
        "Fixed-profile interpolation obstruction only. No new cutoff, "
        "no restriction on larger weight/top-jet supports, new caps, multiplicities, or exception arguments."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dump-certificate", action="store_true")
    args = parser.parse_args()
    if args.dump_certificate:
        print(json.dumps(decode(), indent=2))
    else:
        small_controls()
        replay()
