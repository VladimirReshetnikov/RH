import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPerturbation
import IPRADerivations.Core.Permutation

/-! # The unique correction in a perturbed block equation

If R V is the identity then A + (X + Z R) V = C holds exactly at
Z = C − (A + X V). The equality-bit identity can be used directly
as the indicator of a fiber. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (padd_neg)
open LeanProofs.IPRA.Algebra.WordTranslations (minus subst_minus cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m k t d A C V R Z X : PTm n}

def sub (p m k A B : PTm n) := add p m k A (minus p (k*m) B)

ipra_subst sub [subst_add,subst_minus]

theorem sub_lt (m k A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (sub p m k A B) (size p m k) := add_lt m k A (minus p (k*m) B) hp

theorem sub_add_left (A : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hz : Γ ⊢[PRAAx] lt Z (size p m k)) :
    Γ ⊢[PRAAx] sub p m k (add p m k A Z) A ≐ Z :=
  (add_eq p m k (add_comm m k A Z hp) (.eqRefl (minus p (k*m) A))).eqTrans
    (cancel A hp (lt_congr (.eqRefl _) (size_eq _ _ _) hz))

theorem add_sub_left (A : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] lt C (size p m k)) :
    Γ ⊢[PRAAx] add p m k A (sub p m k C A) ≐ C := by
  let D := minus p (k*m) A
  have e : Γ ⊢[PRAAx] add p m k D A ≐ zero :=
    (add_comm m k D A hp).eqTrans (padd_neg p (k*m) hp A)
  exact (add_comm m k A (sub p m k C A) hp).eqTrans
    ((add_assoc m k C D A hp).eqTrans ((add_eq p m k (.eqRefl C) e).eqTrans (add_zero hp hc)))

theorem equation (A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] lt C (size p m k)) (hz : Γ ⊢[PRAAx] lt Z (size p m k)) :
    Γ ⊢[PRAAx] eqb (add p m k A Z) C ≐ eqb (sub p m k C A) Z := by
  refine Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE ?_))) (.impI ?_)
  · exact (add_eq p m k (.eqRefl A) Prf.hyp0.eqSymm).eqTrans
      (add_sub_left A hp.wk.wk hc.wk.wk)
  exact (add_eq p m k Prf.hyp0.eqSymm (.eqRefl (minus p (k*m) A))).eqTrans
    (sub_add_left A hp.wk hz.wk)

def correction (p m t d X V A C : PTm n) := sub p m d C (add p m d A (mul p m t d X V))

ipra_subst correction [subst_sub,subst_add,subst_mul]

theorem correction_lt (m t d X V A C : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (correction p m t d X V A C) (size p m d) :=
  sub_lt m d C (add p m d A (mul p m t d X V)) hp

theorem correction_hit (A X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] lt C (size p m d)) (hz : Γ ⊢[PRAAx] lt Z (size p m d))
    (h : Γ ⊢[PRAAx] mul p d t d R V ≐ unit p d) :
    Γ ⊢[PRAAx] eqb (add p m d A (mul p m t d (perturb p m d t X Z R) V)) C ≐
      eqb (correction p m t d X V A C) Z := by
  have h1 := le_trans Common.one_le_two hp
  have e := (add_eq p m d (.eqRefl A) (perturb_shift X hp hz h)).eqTrans
    (add_assoc m d A (mul p m t d X V) Z h1).eqSymm
  exact (Common.congrEqb e (.eqRefl C)).eqTrans (equation _ h1 hc hz)

#print axioms correction_hit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
