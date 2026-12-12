import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselSampling

/-! Transfer the original moment bound using one convolution
identity per selected row and the left action on individual
errors. Overlaps among the samples do not enter the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadPairingFlat (slot subst_slot)
open SpreadRepeatedEnergy (flattened subst_flattened translated)
open SpreadClassPairing (combination subst_combination)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadMatrixTrace (read pre same subst_same)
open SpreadMatrixCompression renaming energy → massSq
open SpreadClassMass (price)
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (coisometry)
open SpreadLevelScale (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def samples (V S T : PTm 2) (Q R W F N J G d u y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    let A := inst2 V (var 0) (Syn.shift u)
    let B := inst2 S (var 0) (Syn.shift u)
    let L := Syn.shift d
    isometry A L ⋏
    convolution (Syn.shift Q) (Syn.shift R) (Syn.shift W) B (Syn.shift N)
      (Syn.shift J) (Syn.shift G) (var 0) ⋏
    covariance T (rightMap B (Syn.shift F) (Syn.shift G) (Syn.shift N) (L*L))
      A (Syn.shift G) L (Syn.shift y))

ipra_subst samples [Syn.subst_shift,Syn.shift_subst]

theorem sample_at {V S T : PTm 2} {Q R W F N J G d u y i : PTm n}
    (h : Γ ⊢[PRAAx] samples V S T Q R W F N J G d u y) (hi : Γ ⊢[PRAAx] lt i J) :
    let A := inst2 V i u
    let B := inst2 S i u
    Γ ⊢[PRAAx] isometry A d ⋏ convolution Q R W B N J G i ⋏
      covariance T (rightMap B F G N (d*d)) A G d y := by
  intro A B
  ipra_elim h at i with [hi] using [samples,subst_isometry,subst_convolution,subst_covariance,subst_rightMap]

theorem translations (V S X T : PTm 2) (Q R F N J G d u x y Y : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] samples V S T Q R (weights X G x) F N J G d u y)
    (hy : Γ ⊢[PRAAx] same (combination X T G d x y) Y d d) :
    Γ ⊢[PRAAx] translated V (rightMap R (rightMap Q F N N (d*d)) J N (d*d)) Y J d u := by
  unfold translated
  ipra_enter [hi] with [hd,hy,h] using [subst_rightMap,subst_flattened,subst_isometry,
    subst_same,subst_combination,subst_samples,subst_weights]
  have a := sample_at h hi
  exact .andI a.andE₁ (sample_row X T _ _ _ _ _ _ _ _ _ _ _ _ _ hi hd a.andE₂.andE₁ a.andE₂.andE₂ hy)

theorem before_of_samples (U V S A T : PTm 2) (G b P z d M X Q R F N J u x y : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hp : Γ ⊢[PRAAx] orthogonal Q N) (hr : Γ ⊢[PRAAx] coisometry R J N)
    (budget : Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F N (d*d)))
    (h : Γ ⊢[PRAAx] samples V S T Q R (weights A G x) F N J G d u y)
    (hy : Γ ⊢[PRAAx] same (combination A T G d x y) (ordered U G b P z d M X) d d) :
    Γ ⊢[PRAAx] before U G (coefficient b) P z d M X :=
  before_of_orbit U V G b P z d M X Q R F N J u hb hd hj hp hr budget
    (translations V S A T _ _ _ _ _ _ _ _ _ _ _ hd h hy)

#print axioms translations
#print axioms before_of_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
