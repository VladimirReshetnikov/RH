import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxTrace

/-! Follow an integral Gaussian scalar by its natural residue
and an L¹ bound for its reduced signed parts. This provides a
uniform modulus for a whole centered box, without enumerating
its columns to choose that modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qadd_canonical qmul_canonical)
open GaussianRationalSyntheticCoefficientValues (qadd_recode_left qadd_recode_right
  qmul_recode_left qmul_recode_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_add signed_mul
  signed_canonical recode_code)
open SpreadNeighborScalar (plus minus subst_plus subst_minus)
open SpreadNeighborIntegralResidue (holds subst_holds read add multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def magnitude (q : PTm n) := plus q + minus q

def tracks (q D r A : PTm n) :=
  holds q D r ⋏ le (magnitude q) A

ipra_subst magnitude [subst_plus,subst_minus]
ipra_subst tracks [subst_holds,subst_magnitude]

variable {q x a b D r s A B : PTm n}

theorem from_pair (e : Γ ⊢[PRAAx] recode q ≐ signed a b) :
    Γ ⊢[PRAAx] le (magnitude q) (a+b) := by
  have u : Γ ⊢[PRAAx] fstT (fstT (recode q)) ≐ pairT (monus a b) (monus b a) :=
    (congrFst ((congrFst e).eqTrans ((fst_pair _ _).eqTrans (recode_code _)))).eqTrans (fst_pair _ _)
  unfold magnitude plus minus
  ipra_rw* [u,fst_pair,snd_pair]
  ipra_le sl (Common.monus_le_self a b) + sl (Common.monus_le_self b a)

theorem plus_rule (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] tracks q D r A) (g : Γ ⊢[PRAAx] tracks x D s B) :
    Γ ⊢[PRAAx] tracks (qadd q x) D (r+s) (A+B) := by
  have e := (qadd_congr h.andE₁.andE₁ g.andE₁.andE₁).eqTrans (signed_add _ _ _ _)
  have u := from_pair ((recode_eq _ (qadd_canonical _ _)).eqTrans
    (((qadd_recode_left _ _).eqTrans (qadd_recode_right _ _)).eqSymm.eqTrans e))
  refine .andI (add hd h.andE₁ g.andE₁) (le_trans u ?_)
  unfold tracks magnitude plus minus at h g
  ipra_le sl h.andE₂ + sl g.andE₂

theorem times_rule (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] tracks q D r A) (g : Γ ⊢[PRAAx] tracks x D s B) :
    Γ ⊢[PRAAx] tracks (qmul q x) D (r*s) (A*B) := by
  have e := (qmul_congr h.andE₁.andE₁ g.andE₁.andE₁).eqTrans (signed_mul _ _ _ _)
  have u := from_pair ((recode_eq _ (qmul_canonical _ _)).eqTrans
    (((qmul_recode_left _ _).eqTrans (qmul_recode_right _ _)).eqSymm.eqTrans e))
  refine .andI (multiply hd h.andE₁ g.andE₁) (le_trans u ?_)
  unfold tracks magnitude plus minus at h g
  exact le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul h.andE₂ g.andE₂)

theorem sum_rule (T U V : PTm 2) (N x y z D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      tracks (inst2 T (var 0) (Syn.shift x)) (Syn.shift D) (inst2 U (var 0) (Syn.shift y))
        (inst2 V (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] tracks (sum T N x) D (ap2 (sumF U) N y) (ap2 (sumF V) N z) := by
  ipra_induct_upto N (⟨⟨trivial,trivial⟩,trivial⟩) using [subst_tracks,subst_sum]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero,sum_zero U,sum_zero V] using [subst_tracks]
    have e := (recode_congr (Γ := Γ) signed_zero.eqSymm).eqTrans (recode_eq _ (signed_canonical _ _))
    have v := read hd e
    refine .andI (.andI v.andE₁ ?_) (le_congr (.eqRefl _) (add_zero _) (from_pair e))
    exact v.andE₂.eqTrans (congrAp2 remF ((zero_add _).eqTrans (mul_zero _)) (.eqRefl _))
  · ipra_step [ih,hj] with [hd] using [subst_tracks,subst_sum]
    ipra_rw [GaussianRationalFiniteSum.sum_succ,sum_succ' U,sum_succ' V] using [subst_tracks]
    exact plus_rule hd ih (h.allOpen.wk2.impE hj)

#print axioms times_rule
#print axioms sum_rule

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
