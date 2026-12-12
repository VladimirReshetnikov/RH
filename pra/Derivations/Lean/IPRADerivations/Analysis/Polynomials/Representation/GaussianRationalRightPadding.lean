import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! Append an arbitrary number of trailing zero coefficients to a
stored Horner list. Evaluating the list multiplies by the corresponding power. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.Analysis.GaussianRationalRightPadding

open_ipra
open GaussianRationalHorner (evaluate horner hornerF horner_succ horner_canonical qmul qzero)
open GaussianRationalLinearProduct (padded_inside padded_outside horner_ext qadd_zero_right)
open GaussianRationalPolynomialBuffers (appendBody append_body_at)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalReciprocal (power power_zero power_succ subst_power)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pad (C j : PTm n) := sequence appendBody (length C+j) C
ipra_subst pad [subst_length]

theorem pad_length (C j : PTm n) : Γ ⊢[PRAAx] length (pad C j) ≐ length C+j := sequence_length _ _ _

theorem inside (C j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length C)) :
    Γ ⊢[PRAAx] entry (pad C j) i ≐ entry C i :=
  (sequence_decode appendBody (lt_of_lt_of_le hi (le_add_right _ _))).eqTrans
    ((append_body_at C i).eqTrans (padded_inside C (length C) i hi))

theorem outside (C j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length C+j))
    (past : Γ ⊢[PRAAx] le (length C) i) :
    Γ ⊢[PRAAx] entry (pad C j) i ≐ qzero :=
  (sequence_decode appendBody hi).eqTrans ((append_body_at C i).eqTrans (padded_outside C (length C) i past))

private theorem prefix_value (C j z : PTm n) :
    Γ ⊢[PRAAx] horner (pad C j) z (length C) ≐ evaluate C z := by
  refine horner_ext _ _ _ _ _ ?_ (le_refl _)
  ipra_enter [hi] using [subst_pad,subst_length,subst_entry]
  ipra_scope i sh Δ
  exact inside (sh C) (sh j) i hi

private def law (C z N j : PTm n) : Fm PTm n :=
  horner (pad C N) z (length C+j) ≐ qmul (evaluate C z) (power z j)

ipra_subst law [subst_pad,subst_length,GaussianRationalHorner.subst_horner,GaussianRationalHorner.subst_evaluate,
  GaussianRationalHorner.subst_qmul,subst_power]

private theorem base (C z N : PTm n) : Γ ⊢[PRAAx] law C z N zero := by
  unfold law
  have left := (congrAp3 (Γ := Γ) hornerF (add_zero (length C)) (.eqRefl (pad C N)) (.eqRefl z)).eqTrans (prefix_value C N z)
  have right := (qmul_congr (Γ := Γ) (.eqRefl (evaluate C z)) (power_zero z)).eqTrans
    (qmul_one_right _ (horner_canonical _ _ _))
  exact left.eqTrans right.eqSymm

private theorem step (C z N j : PTm n) (more : Γ ⊢[PRAAx] lt j N) (prev : Γ ⊢[PRAAx] law C z N j) :
    Γ ⊢[PRAAx] law C z N (succ j) := by
  unfold law at prev ⊢
  have idx : Γ ⊢[PRAAx] lt (length C+j) (length C+N) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl (length C)) more)
  have zeroAt := outside C N (length C+j) idx (le_add_right _ _)
  have product := qmul_congr prev (.eqRefl z)
  exact (congrAp3 hornerF (by ipra_ring : Γ ⊢[PRAAx] length C+succ j ≐ succ (length C+j))
    (.eqRefl _) (.eqRefl _)).eqTrans ((horner_succ _ _ _).eqTrans
      ((qadd_congr product zeroAt).eqTrans
        ((qadd_zero_right _ (GaussianRationalHorner.qmul_canonical _ _)).eqTrans
          ((GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans
            (qmul_congr (.eqRefl _) (power_succ z j).eqSymm)))))

private theorem prefix_law (C z N j : PTm n) (room : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] law C z N j := by
  ipra_induct_upto j using [subst_law]
  · exact base C z N
  · let S (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (S j) :: law (S C) (S z) (S N) i :: Γ.map Fm.shift
    have rs : Δ ⊢[PRAAx] le (S j) (S N) := (Order.shift_le room).wk.wk
    exact step (S C) (S z) (S N) i (lt_of_lt_of_le Prf.hyp0 rs) Prf.hyp1

/-- The stored, zero-padded list is the exact polynomial Y^j times the source. -/
theorem evaluate_pad (C z j : PTm n) :
    Γ ⊢[PRAAx] evaluate (pad C j) z ≐ qmul (evaluate C z) (power z j) :=
  (congrAp3 hornerF (pad_length C j) (.eqRefl _) (.eqRefl _)).eqTrans (prefix_law C z j j (le_refl _))

#print axioms evaluate_pad

end LeanProofs.IPRA.Analysis.GaussianRationalRightPadding
