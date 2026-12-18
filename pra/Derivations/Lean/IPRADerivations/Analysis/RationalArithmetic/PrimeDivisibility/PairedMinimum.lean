import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.AbsoluteComparison
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PairedValuations

/-! # Minimal absolute value of a simultaneous integral scale -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegerNormalization (positivePart)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c : PTm n} (f g : ZT 2) (x N : PTm n)

theorem pairedScale_le (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p c))
    (h : Γ ⊢[PRAAx] lt p N ⟶ zle (f.subst ![p,x]) (value p c) ⋏
      zle (g.subst ![p,x]) (value p c)) :
    Γ ⊢[PRAAx] zle (value p (pairedScale f g x N)) (value p c) := by
  ipra_cases lt_or_le p N as [hi,large] with [hp,hc,h]
  · have eq := pairedScale_exact f g x N hp hi
    have t := h.impE hi
    have sign := le_congr (zero_add _) (add_zero _) hc
    have rep : _ ⊢[PRAAx] ZT.eq (ZT.ofNat (positivePart (value p c))) (value p c) :=
      (add_comm _ _).eqTrans ((eq_add_of_le sign).eqSymm.eqTrans (add_zero _).eqSymm)
    have m := paired_minimal (f.subst ![p,x]) (g.subst ![p,x]) (k := positivePart (value p c))
      (by ipra_zle zsl t.andE₁ with ZT.toZ_eq rep)
      (by ipra_zle zsl t.andE₂ with ZT.toZ_eq rep)
    have bound : _ ⊢[PRAAx] zle (ZT.ofNat (pairedExponent (f.subst ![p,x]) (g.subst ![p,x])))
        (ZT.ofNat (positivePart (value p c))) := add_le_add_right zero m
    ipra_zle zsl bound with -ZT.toZ_eq eq - ZT.toZ_eq rep
  · have eq := prescribed_outside (ZT.ofNat (pairedExponent f g)) x N hp large
    unfold pairedScale
    ipra_zle zsl hc with -ZT.toZ_eq eq

theorem pairedScale_minimal (hc : Γ ⊢[PRAAx] nonzero c)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      zle (ZT.ofNat zero) (value (var 0) (Syn.shift c)) ⋏ (lt (var 0) (Syn.shift N) ⟶
        zle (f.subst ![var 0,Syn.shift x]) (value (var 0) (Syn.shift c)) ⋏
        zle (g.subst ![var 0,Syn.shift x]) (value (var 0) (Syn.shift c))))) :
    Γ ⊢[PRAAx] le (absCross (pairedScale f g x N) c) (absCross c (pairedScale f g x N)) := by
  apply absCross_le (pairedScale_nonzero _ _ _ _) hc
  ipra_enter [hp] using [subst_pairedScale]
  have b := h.allOpen.wk.impE hp
  exact pairedScale_le f g _ _ hp b.andE₁ b.andE₂

#print axioms pairedScale_le
#print axioms pairedScale_minimal

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
