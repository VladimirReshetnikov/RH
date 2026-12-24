import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialProjection
import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialRecurrence
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonNormalizedRotation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ProjectorCyclicAction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ProjectorTranslation

/-! # The projected Newton sequence satisfies the quadratic recurrence

Projection removes the constant bias in every degree. The wrap at
degree zero contributes the projector itself, which is the identity
on the projected vectors. This supplies the whole finite shift law. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add)
open LeanProofs.IPRA.Analysis.RationalAlgebra (add_congr)
open Ramanujan (rationalProjector subst_rationalProjector rationalProjector_translate
  rationalProjector_fixed_at rationalProjector_phase rationalProjector_basis_zero_at)
open CyclicBinomial (coord coord_congr product forward)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N c : PTm n}

def projected (N m : PTm n) :=
  rationalProduct (cyclicTensor N) N (rationalProjector N) (vector N m)
ipra_subst projected [subst_rationalProduct,subst_cyclicTensor,subst_rationalProjector,subst_vector]

def series : PTm 2 := projected (var 1) (var 0)

theorem series_at (N m : PTm n) :
    Γ ⊢[PRAAx] inst2 series m N ≐ projected N m := by
  ipra_eval! [series,subst_projected]

private theorem lift_series (N i : PTm n) :
    Γ ⊢[PRAAx] inst2 series i N ≐
      rationalProduct (cyclicTensor N) N (rationalProjector N) (inst2 vectors i N) := by
  refine (series_at N i).eqTrans ?_
  unfold projected
  ipra_congr_app rationalProduct [.eqRefl (cyclicTensor N),.eqRefl N,
    .eqRefl (rationalProjector N),(vectors_at N i).eqSymm] using [subst_rationalProduct]

theorem projected_transform (N m : PTm n) :
    Γ ⊢[PRAAx] binomialVector series N m N ≐ rationalProduct (cyclicTensor N) N
      (rationalProjector N) (binomialVector vectors N m N) := by
  refine CyclicBinomial.binomial_projection vectors series N m (rationalProjector N) N N ?_
  ipra_enter [_hi] using [subst_rationalProjector]
  exact lift_series _ _

theorem projected_turn (N m : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor N) N (rationalProjector N) (turn N m) ≐
      phaseVector N one (binomialVector series N m N) := by
  refine (rationalProjector_phase N one _).eqTrans ?_
  ipra_congr_app phaseVector [.eqRefl N,.eqRefl one,(projected_transform N m).eqSymm]
    using [subst_phaseVector]

theorem projected_succ (m : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] projected N (succ m) ≐ phaseVector N one (binomialVector series N (succ m) N) := by
  refine (rationalProjector_translate (bias N (succ m)) _ (turn N (succ m)) hn ?_).eqTrans
    (projected_turn _ _)
  ipra_enter [hi] with [hn] using [subst_vector,subst_turn,subst_bias]
  exact vector_succ (Syn.shift m) hn hi

theorem projected_zero (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] projected N zero ≐ rationalAdd N (rationalProjector N)
      (phaseVector N one (binomialVector series N zero N)) := by
  refine (rationalProjector_translate (bias N zero) _
    (rationalAdd N (rationalBasis N zero) (turn N zero)) hn ?_).eqTrans
      (rational_product_eq_add _ _ _ _ _ _ ?_)
  · ipra_enter [hi] with [hn] using [subst_vector,subst_bias,subst_turn,subst_rationalAdd,subst_rationalBasis]
    exact vector_zero hn hi
  · ipra_bind i hi shifting [N] using [subst_cyclicTensor,subst_rationalProjector,subst_rationalAdd,
      subst_rationalBasis,subst_turn,subst_phaseVector,subst_binomialVector]
    exact ipra_chain [
      rational_coordinate_add_right _ _ _ _ _ _,
      ← add_congr (rational_product_at _ _ _ _ i hi) (rational_product_at _ _ _ _ i hi),
      add_congr (rationalProjector_basis_zero_at hi) (entry_congr (projected_turn N' zero) (.eqRefl i))]

private theorem projected_pos {i : PTm n} (hn : Γ ⊢[PRAAx] le two N) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] projected N i ≐ phaseVector N one (binomialVector series N i N) := by
  ipra_rw [Common.pos_of_one_le hi] using [subst_projected,subst_phaseVector,subst_binomialVector]
  exact projected_succ _ hn

theorem series_forward (m : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] forward series N one m N := by
  unfold forward
  ipra_enter [hi,_hb] with [hn]
  exact (series_at _ _).eqTrans (projected_pos hn hi)

theorem series_fixed (m : PTm n) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] coord N (rationalProjector N) (inst2 series m N) c ≐ entry (inst2 series m N) c :=
  ipra_chain [coord_congr (.eqRefl _) (series_at N m), rationalProjector_fixed_at (vector N m) hc,
    ← entry_congr (series_at N m) (.eqRefl c)]

/-- At every residue, the binomial square in degree m is the sum of
the two consecutive projected coefficients. -/
theorem quadratic (m : PTm n) (hn : Γ ⊢[PRAAx] le two N) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] product series series N c m N N ≐
      add (entry (projected N (succ m)) c) (entry (projected N m) c) := by
  have seed := (series_at N zero).eqTrans (projected_zero hn)
  exact (CyclicBinomial.quadratic hn hc (series_forward (succ m) hn) seed
    (series_fixed m hc) (series_fixed (succ m) hc)).eqTrans
    (add_congr (entry_congr (series_at N _) (.eqRefl c)) (entry_congr (series_at N _) (.eqRefl c)))

#print axioms series_at
#print axioms projected_transform
#print axioms projected_turn
#print axioms projected_succ
#print axioms projected_zero
#print axioms series_forward
#print axioms series_fixed
#print axioms quadratic

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
