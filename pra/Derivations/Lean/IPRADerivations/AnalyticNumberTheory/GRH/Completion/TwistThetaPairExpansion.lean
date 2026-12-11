import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistReflectedPairProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalOuterProductSum

/-! At each reflection index, expand the squared magnitude of a finite
theta sum into its two input indices. The weight body already contains
the Gaussian sample and the bounded complex coefficient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairExpansion

open_ipra
open LeanProofs.IPRA.Analysis
open TwistReflectedPairProduct (rowPositive rowNegative row_product)
open TwistOddPartSquare (oddPart)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (rowFirst)
open GaussianRationalConjugation (point subst_point point_mul point_embed point_congr)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at)
open GaussianRationalOuterProductSum (entry_at conjugate_square)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def signedPoint (p q : PTm n) : PTm n := embed (normalize (⟨p, q⟩ : ZT n) one)

ipra_subst signedPoint [ZT.subst]

private theorem signed_mul (p q u v : PTm n) :
    Γ ⊢[PRAAx] qmul (signedPoint p q) (signedPoint u v) ≐
      signedPoint (p*u+q*v) (p*v+q*u) := by
  unfold signedPoint
  refine (embed_multiply _ _).eqSymm.eqTrans (embed_congr ?_)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (RationalRepresentations.represents_multiply _ _ _ _ _ _
      (normalize_preserves_value _ _ (le_refl one)) (normalize_preserves_value _ _ (le_refl one)))
    (normalize_preserves_value _ _ (le_refl one)) (by ipra_le 0) (le_refl one) ?_
  apply ZT.derive
  simp
  exact (ZT.toZ_mul (Γ := Γ) ⟨p, q⟩ ⟨u, v⟩).symm

/-- The Gaussian real code for the reflected character of a positive input. -/
def character (X a i : PTm n) : PTm n := signedPoint (rowPositive X a i) (rowNegative X a i)

ipra_subst character [rowPositive, rowNegative, oddPart, subst_inst2, subst_ap2]

private theorem character_mul (X a b i : PTm n) (hi : Γ ⊢[PRAAx] lt i X)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] qmul (character X a i) (character X b i) ≐ character X (a*b) i := by
  ipra_rcases (row_product X i a b hi ha hb) as ⟨hp, hq⟩
  unfold character
  ipra_rw [hp, hq]
  exact signed_mul _ _ _ _

def thetaTerm (f : PTm 2) (X i x a : PTm n) : PTm n :=
  qmul (inst2 f a x) (character X (succ a) i)

def pairTerm (f : PTm 2) (X i x a b : PTm n) : PTm n :=
  qmul (qmul (inst2 f a x) (point (inst2 f b x))) (character X (succ a*succ b) i)

ipra_subst thetaTerm
ipra_subst pairTerm

private theorem pair_read (f : PTm 2) (X i x a b : PTm n) (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] qmul (thetaTerm f X i x a) (point (thetaTerm f X i x b)) ≐ pairTerm f X i x a b := by
  unfold thetaTerm pairTerm
  have real : Γ ⊢[PRAAx] point (character X (succ b) i) ≐ character X (succ b) i := point_embed _
  refine (qmul_congr (.eqRefl _) ((point_mul _ _).eqTrans (qmul_congr (.eqRefl _) real))).eqTrans ?_
  exact (GaussianRationalPowerAlgebra.qmul_shuffle _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (character_mul _ _ _ _ hi (Common.succ_pos a) (Common.succ_pos b)))

def rowData (X i x : PTm n) : PTm n := pairT X (pairT i x)

ipra_subst rowData

def thetaBody (f : PTm 2) : PTm 2 :=
  thetaTerm f (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def pairBody (f : PTm 2) : PTm 3 :=
  pairTerm f (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

private theorem theta_body_at (f : PTm 2) (X i x a : PTm n) :
    Γ ⊢[PRAAx] inst2 (thetaBody f) a (rowData X i x) ≐ thetaTerm f X i x a := by
  simp only [thetaBody, inst2, subst_thetaTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, rowData]
  ipra_rw [fst_pair, snd_pair, fst_pair, snd_pair]

private theorem pair_body_at (f : PTm 2) (X i x a b : PTm n) :
    Γ ⊢[PRAAx] inst3 (pairBody f) a b (rowData X i x) ≐ pairTerm f X i x a b := by
  simp only [pairBody, inst3, subst_pairTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, rowData]
  ipra_rw [fst_pair, snd_pair, fst_pair, snd_pair]

/-- Exact pair expansion at an arbitrary in-range index, for any Gaussian
rational coefficient body and any finite input cutoff. -/
theorem expand_at (f : PTm 2) (N X i x : PTm n) (hi : Γ ⊢[PRAAx] lt i X) :
    let data := rowData X i x
    let theta := sum (thetaBody f) N data
    Γ ⊢[PRAAx] qmul theta (point theta) ≐ rowFirst (pairBody f) N N data := by
  dsimp only
  refine (conjugate_square (thetaBody f) N (rowData X i x)).eqSymm.eqTrans ?_
  ipra_qsum_congr with [hi] using [subst_rowData]
  ipra_qsum_congr with [hi] using [subst_rowData]
  rw [entry_at, point_body_at]
  let X' := Syn.shift (Syn.shift X)
  let i' := Syn.shift (Syn.shift i)
  let x' := Syn.shift (Syn.shift x)
  refine (qmul_congr ?_ (point_congr ?_)).eqTrans
    ((pair_read f X' i' x' (var 1) (var 0) hi).eqTrans (pair_body_at f X' i' x' (var 1) (var 0)).eqSymm)
  · exact (congrInst2 (thetaBody f) (.eqRefl _) (fst_pair _ _)).eqTrans (theta_body_at f X' i' x' (var 1))
  · exact (congrInst2 (thetaBody f) (.eqRefl _) (snd_pair _ _)).eqTrans (theta_body_at f X' i' x' (var 0))

#print axioms expand_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairExpansion
