import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFamilyReindex

/-! Pay each Gaussian pair weight against a single reflected character
prefix, by factoring its coefficient out of the reflection sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCharacterFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point)
open GaussianRationalFiniteSum renaming sum → gsum, subst_sum → subst_gsum
open GaussianRationalFubini (column)
open GaussianSignedPoint (signed_at)
open TwistOddPartSquare (oddPart)
open DyadicCharacterReflection (reflectedBody)
open JacobiImprimitiveReflection (positiveBody negativeBody reflectedPositive reflectedNegative)
open TwistThetaPairExpansion
  (signedPoint subst_signedPoint character pairTerm pairBody pair_body_at rowData subst_rowData)
open TwistThetaFamilyReindex (familyData subst_familyData grid grid_at moment by_pair)
open TwistSquarePairIndex (pairSize leftIndex rightIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianSignedPoint (signed_prefix)

/-- The coefficient product uses the original unshifted input slots. -/
def coefficient (f : PTm 2) (N j x : PTm n) : PTm n :=
  qmul (inst2 f (quo j N) x) (point (inst2 f (rem j N) x))

/-- Each pair carries the magnitude-sensitive signed prefix of the
literal Jacobi rows. -/
def pairWeight (f : PTm 2) (N X j x : PTm n) : PTm n :=
  let m := oddPart (leftIndex N j*rightIndex N j)
  qmul (coefficient f N j x) (signedPoint (reflectedPositive X m) (reflectedNegative X m))

ipra_subst coefficient
ipra_subst pairWeight [TwistSquarePairIndex.subst_leftIndex, TwistSquarePairIndex.subst_rightIndex,
  oddPart, reflectedPositive, reflectedNegative, subst_ap2]

def weightBody (f : PTm 2) : PTm 2 :=
  pairWeight f (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

theorem weight_at (f : PTm 2) (N X j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightBody f) j (familyData N X x) ≐ pairWeight f N X j x := by
  simp only [weightBody, inst2, subst_pairWeight, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, familyData]
  ipra_rw [fst_pair, snd_pair, fst_pair, snd_pair]

private theorem column_at (f : PTm 2) (N X j x : PTm n) :
    Γ ⊢[PRAAx] column (grid f) j X (familyData N X x) ≐ pairWeight f N X j x := by
  let m := oddPart (leftIndex N j*rightIndex N j)
  let p := reflectedBody positiveBody
  let q := reflectedBody negativeBody
  let data := pairT X (pairT m m)
  unfold pairWeight
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl (coefficient f N j x)) (signed_prefix p q X data))
  ipra_qsum_congr using [subst_familyData, subst_coefficient, subst_pairT, subst_ap2,
    TwistSquarePairIndex.subst_leftIndex, TwistSquarePairIndex.subst_rightIndex, oddPart]
  let M := Syn.shift N
  let Y := Syn.shift X
  let k := Syn.shift j
  let z := Syn.shift x
  let d := oddPart (succ (quo k M)*succ (rem k M))
  let data' := pairT Y (pairT d d)
  have data_eq : Syn.subst (fun v => var v.succ) data = data' := by
    simp only [data, m, data', d, M, Y, k, Syn.shift, oddPart, leftIndex, rightIndex,
      subst_pairT, subst_ap2, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero]
  rw [data_eq, signed_at p q (var 0) data']
  change _ ⊢[PRAAx] inst3 (grid f) (var 0) k (familyData M Y z) ≐
    pairTerm f Y (var 0) z (quo k M) (rem k M)
  exact (grid_at f M Y (var 0) k z).eqTrans (pair_body_at f Y (var 0) z (quo k M) (rem k M))

/-- The complete finite moment is the original flattened pair sum,
with each coefficient multiplied by the exact original signed prefix. -/
theorem fold_by_pair (f : PTm 2) (N X x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] moment f N X x ≐ gsum (weightBody f) (pairSize N) (familyData N X x) := by
  refine (by_pair f N X x hN).eqTrans ?_
  ipra_qsum_congr using [subst_familyData]
  exact (column_at f (Syn.shift N) (Syn.shift X) (var 0) (Syn.shift x)).eqTrans
    (weight_at f (Syn.shift N) (Syn.shift X) (var 0) (Syn.shift x)).eqSymm

#print axioms fold_by_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCharacterFold
