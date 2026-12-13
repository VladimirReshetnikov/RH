import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkSlice

/-! A homogeneous finite sum from an arbitrary rational coefficient
program. Keep the same base parameter throughout all evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMonicReconstruction (spike subst_spike)
open RationalGaussianEmbedding (embed subst_embed)
open MonomialValue (monomial subst_monomial)
open MinorSubst (digitTotal subst_digitTotal seriesBuffer subst_seriesBuffer series_buffer_read)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientBody (F : PTm 2) : PTm 2 := embed F

theorem coefficient_at (F : PTm 2) (i x : PTm n) :
    inst2 (coefficientBody F) i x = embed (inst2 F i x) := by
  simp only [coefficientBody,inst2,subst_embed]

theorem buffer_at (F : PTm 2) (x J i : PTm n) (hi : Γ ⊢[PRAAx] le i J) :
    Γ ⊢[PRAAx] exponentCoefficient (seriesBuffer (coefficientBody F) J x) J i ≐
      embed (inst2 F i x) := by
  rw [← coefficient_at]
  exact (exponent_inside _ _ _ hi).eqTrans (series_buffer_read _ _ _ _ hi)

def termCoefficient (F : PTm 2) (x d U i : PTm n) :=
  spike d (embed (inst2 F i x)) (digitTotal (succ d) U i)
ipra_subst termCoefficient [subst_spike,subst_embed,subst_inst2,subst_digitTotal]

def partData (x d U : PTm n) := pairT x (pairT d U)
ipra_subst partData

def homogeneousBody (F : PTm 2) : PTm 2 :=
  let a := sndT (var 1)
  termCoefficient F (fstT (var 1)) (fstT a) (sndT a) (var 0)

theorem homogeneous_at (F : PTm 2) (x d U i : PTm n) :
    Γ ⊢[PRAAx] inst2 (homogeneousBody F) i (partData x d U) ≐ termCoefficient F x d U i := by
  ipra_eval [homogeneousBody,partData,subst_termCoefficient]

def partBody (F : PTm 2) : PTm 2 :=
  let v := sndT (var 1)
  let a := sndT v
  qmul (inst2 (homogeneousBody F) (var 0) v)
    (monomial (fstT (var 1)) (succ (fstT a)) (sndT a) (var 0))

def part (F : PTm 2) (x d U J w : PTm n) :=
  GaussianRationalFiniteSum.sum (partBody F) J (pairT w (partData x d U))
ipra_subst part [GaussianRationalFiniteSum.subst_sum]

theorem part_at (F : PTm 2) (x d U w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (partBody F) i (pairT w (partData x d U)) ≐
      qmul (termCoefficient F x d U i) (monomial w (succ d) U i) := by
  ipra_eval [partBody,partData,subst_inst2,subst_qmul,subst_monomial]

#print axioms coefficient_at
#print axioms buffer_at
#print axioms homogeneous_at
#print axioms part_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
