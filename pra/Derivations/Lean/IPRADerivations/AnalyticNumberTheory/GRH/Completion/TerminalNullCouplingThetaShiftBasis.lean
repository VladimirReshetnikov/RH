import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonicBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBinomialRoot

/-! Divide a vector supported from I onwards by the I-th power of the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (fold_product scalar_right_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (fold_length_congr product_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open MonicBasis (generator_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generatorPower (q D R S i : PTm n) := monicPower q D R S (MonicBasis.basis q D one) i
ipra_subst generatorPower [subst_monicPower,MonicBasis.subst_basis]

theorem shifted_basis (q D R S I i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hi : Γ ⊢[PRAAx] lt i D) (live : Γ ⊢[PRAAx] le I i) :
    let basisAt := MonicBasis.basis q D
    Γ ⊢[PRAAx] monicMul q D R S (generatorPower q D R S I) (basisAt (monus i I)) ≐ basisAt i := by
  intro basisAt
  have d := le_trans Common.one_le_two hD
  have low := lt_of_le_of_lt (Common.monus_le_self i I) hi
  have e := generator_power q D R S (monus i I) hq hD hR low
  refine (product_congr _ _ _ (.eqRefl _) e.eqSymm).eqTrans ?_
  refine (monic_power_add _ _ _ _ _ _ _ hq d hR).eqSymm.eqTrans ?_
  exact (fold_length_congr (var 1) _ _ _ _ _ (eq_add_of_le live).eqSymm).eqTrans
    (generator_power _ _ _ _ _ hq hD hR hi)

def shiftBody : PTm 2 :=
  let q := fstT (var 1)
  let D := sndT (var 1)
  let i := var 0
  scalarVector q (fstT D) (entry (sndT (sndT D)) i)
    (MonicBasis.basis q (fstT D) (monus i (fstT (sndT D))))

theorem shift_at (q D I A i : PTm n) :
    Γ ⊢[PRAAx] inst2 shiftBody i (pairT q (pairT D (pairT I A))) ≐
      scalarVector q D (entry A i) (MonicBasis.basis q D (monus i I)) := by
  ipra_eval [shiftBody,subst_scalarVector,subst_entry,MonicBasis.subst_basis]

theorem shift_row (q D R S I A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hi : Γ ⊢[PRAAx] lt i D) (low : Γ ⊢[PRAAx] lt i I ⟶ entry A i ≐ zero) :
    Γ ⊢[PRAAx] monicMul q D R S (generatorPower q D R S I)
      (inst2 shiftBody i (pairT q (pairT D (pairT I A)))) ≐
      inst2 basisSumBody i (pairT q (pairT D A)) := by
  have pos := le_trans Common.one_le_two hq
  refine (product_congr _ _ _ (.eqRefl _) (shift_at _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (basis_sum_at _ _ _ _).eqSymm)
  refine (monic_scalar_right _ _ _ _ _ _ _ pos (le_trans Common.one_le_two hD)).eqTrans ?_
  ipra_cases (lt_or_le i I) as [small,live] with [hq,hD,hR,hi,low,pos]
  · have z : _ ⊢[PRAAx] dvd q (entry A i) :=
      (congrAp2 remF (low.impE small) (.eqRefl _)).eqTrans (rem_zero _)
    exact (scalar_vector_dvd _ _ _ _ pos z).eqTrans (scalar_vector_dvd _ _ _ _ pos z).eqSymm
  · exact scalar_right_congr _ _ _ (shifted_basis _ _ _ _ _ _ hq hD hR hi live)

def shiftVector (q D I A : PTm n) :=
  residueVectorSumFold shiftBody q D D (pairT q (pairT D (pairT I A)))
ipra_subst shiftVector [subst_residueVectorSumFold]

theorem shift_vector (q D R S I A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶ entry (Syn.shift A) (var 0) ≐ zero)) :
    Γ ⊢[PRAAx] monicMul q D R S (generatorPower q D R S I) (shiftVector q D I A) ≐
      scalarVector q D one A := by
  refine Prf.eqTrans ?_ (basis_sum q D A hq)
  refine fold_product shiftBody basisSumBody q D R S _ D _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hD,hR] using [subst_generatorPower,subst_inst2]
  exact shift_row _ _ _ _ _ _ _ hq hD hR hi low.allOpen.wk

#print axioms shifted_basis
#print axioms shift_at
#print axioms shift_row
#print axioms shift_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
