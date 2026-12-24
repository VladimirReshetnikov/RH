import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalReciprocalLayers
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalThresholdRows

/-! # Reading a threshold table by columns

Each column recovers the original reciprocal after adding back
the same share of its numerator at the final size. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ReciprocalThreshold

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalFubini (column_entry columnBody)
open RationalAlgebra (add_congr)
open RationalArithmetic (add)
open RationalFiniteFubini (column columnSumBody column_sum_at)
open RationalFiniteSum (term reciprocal_layers)
open RationalNonnegativePowers (fraction_congr)

def share (a : PTm 2) : PTm 2 :=
  fraction (inst2 a (var 0) (sndT (var 1))) (fstT (var 1))

theorem share_at {n : ℕ} {Γ : List (Fm PTm n)} (a : PTm 2) (i v z : PTm n) :
    Γ ⊢[PRAAx] term (share a) i (pairT v z) ≐ fraction (inst2 a i z) v := by
  rw [term,inst2]
  simp only [share,subst_fraction,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact fraction_congr (congrInst2 a (.eqRefl _) (snd_pair _ _)) (fst_pair _ _)

variable {M : PRAModel} {x : M.V} {u : PTm 2} {i z m : PTm 1}

theorem column_value (a : PTm 2) (low : le one (inst2 u i z) ∈ theory M x)
    (high : le (inst2 u i z) (succ m) ∈ theory M x) :
    (term (fraction a u) i z ≐ add
      (term (columnSumBody (table a u)) i (pairT m z))
      (term (share a) i (pairT (succ m) z))) ∈ theory M x := by
  have eq := reciprocal_layers (a := inst2 a i z) (f := columnBody (table a u))
    (y := pairT i z) low high (by
      intro t _
      ipra_derive []
      exact (column_entry _ _ _ _).eqTrans (entry a u t i z))
  have read : term (fraction a u) i z = fraction (inst2 a i z) (inst2 u i z) := by
    simp only [term,inst2,subst_fraction]
  rw [read]
  ipra_derive [eq]
  exact ((add_congr (column_sum_at _ _ _ _) (share_at _ _ _ _)).eqTrans eq).eqSymm

#print axioms share_at
#print axioms column_value

end LeanProofs.IPRA.Analysis.ReciprocalThreshold
