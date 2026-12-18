import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.InductTactics

/-! # The least common nonnegative valuation for two signed prices

Below a finite horizon take the maximum of zero and the two prices.
The resulting scalar meets both requests whenever they are
nonpositive beyond the horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegerNormalization (positivePart)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k : PTm n} (a b : ZT n)

def pairedExponent := positivePart a + monus (positivePart b) (positivePart a)

private theorem dominated {a : ZT n} (h : Γ ⊢[PRAAx] le (positivePart a) k) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat k) :=
  le_congr (add_zero _).eqSymm (add_comm _ _)
    (le_trans (Common.le_add_monus a.pos a.neg) (add_le_add_left _ h))

theorem paired_dominates :
    Γ ⊢[PRAAx] zle a (ZT.ofNat (pairedExponent a b)) ⋏
      zle b (ZT.ofNat (pairedExponent a b)) :=
  .andI (dominated (le_add_right _ _)) (dominated (Common.le_add_monus _ _))

theorem paired_minimal (ha : Γ ⊢[PRAAx] zle a (ZT.ofNat k))
    (hb : Γ ⊢[PRAAx] zle b (ZT.ofNat k)) :
    Γ ⊢[PRAAx] le (pairedExponent a b) k := by
  have bound {v : ZT n} (h : Γ ⊢[PRAAx] zle v (ZT.ofNat k)) : Γ ⊢[PRAAx] le (positivePart v) k :=
    Order.monus_le_of_le_add (le_congr (add_zero _) (add_comm _ _) h)
  have l := bound ha
  have r := bound hb
  have e := eq_add_of_le l
  exact le_congr (.eqRefl _) e.eqSymm
    (add_le_add_left _ (Order.monus_le_of_le_add (le_congr (.eqRefl _) e r)))

variable (f g : ZT 2) (x N : PTm n)

def pairedScale := prescribed (ZT.ofNat (pairedExponent f g)) x N

ipra_subst pairedScale [subst_prescribed]

theorem pairedScale_nonzero : Γ ⊢[PRAAx] nonzero (pairedScale f g x N) :=
  prescribed_nonzero _ _ _

theorem pairedScale_exact (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] ZT.eq (value p (pairedScale f g x N))
      (ZT.ofNat (pairedExponent (f.subst ![p,x]) (g.subst ![p,x]))) := by
  simpa only [pairedScale, pairedExponent, ZT.subst_ofNat, PTm.subst_monus, PTm.subst_add,
    RationalIntegerNormalization.subst_positivePart] using
      prescribed_at (ZT.ofNat (pairedExponent f g)) x N hp hi

theorem pairedScale_at (hp : Γ ⊢[PRAAx] prime p)
    (out : Γ ⊢[PRAAx] le N p ⟶ zle (f.subst ![p,x]) (ZT.ofNat zero) ⋏
      zle (g.subst ![p,x]) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (f.subst ![p,x]) (value p (pairedScale f g x N)) ⋏
      zle (g.subst ![p,x]) (value p (pairedScale f g x N)) := by
  ipra_cases lt_or_le p N as [hi,large] with [hp,out]
  · have eq := pairedScale_exact f g x N hp hi
    have dom := paired_dominates (Γ := lt p N :: Γ) (f.subst ![p,x]) (g.subst ![p,x])
    exact .andI (by ipra_zle zsl dom.andE₁ with ZT.toZ_eq eq)
      (by ipra_zle zsl dom.andE₂ with ZT.toZ_eq eq)
  · have eq := prescribed_outside (ZT.ofNat (pairedExponent f g)) x N hp large
    have h := out.impE large
    unfold pairedScale
    exact .andI (by ipra_zle zsl h.andE₁ with ZT.toZ_eq eq)
      (by ipra_zle zsl h.andE₂ with ZT.toZ_eq eq)

theorem pairedScale_shift (N : PTm 1) {Δ : List (Fm PTm 2)}
    (hp : Δ ⊢[PRAAx] prime (var 0))
    (out : Δ ⊢[PRAAx] le (Syn.shift N) (var 0) ⟶
      zle f (ZT.ofNat zero) ⋏ zle g (ZT.ofNat zero)) :
    let c := Syn.shift (pairedScale f g (var 0) N)
    Δ ⊢[PRAAx] nonzero c ⋏ zle f (value (var 0) c) ⋏ zle g (value (var 0) c) := by
  have id₂ : (![var 0,var 1] : Fin 2 → PTm 2) = Syn.var := by
    funext i
    fin_cases i <;> rfl
  have same (v : ZT 2) : v.subst ![var 0,var 1] = v := by
    rw [id₂]
    simp only [ZT.subst,Syn.subst_id]
  simp only [Syn.shift,subst_pairedScale,Syn.subst_var]
  refine .andI (pairedScale_nonzero _ _ _ _) ?_
  have h := pairedScale_at f g (var 1) (Syn.shift N) hp
  rw [same f, same g] at h
  exact h out

#print axioms pairedScale_shift
#print axioms paired_dominates
#print axioms paired_minimal
#print axioms pairedScale_nonzero
#print axioms pairedScale_exact
#print axioms pairedScale_at

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
