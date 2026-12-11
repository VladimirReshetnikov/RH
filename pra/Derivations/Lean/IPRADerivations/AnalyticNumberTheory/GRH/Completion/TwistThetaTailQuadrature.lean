import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTailIntegrand
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveAxisBound
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexClockRescale
import IPRADerivations.Core.EvalTactics

/-! The finite reciprocal-time quadrature beyond time sixteen, at the
same uniform step as the detector's fine samples. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTailQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents subst_fraction)
open GaussianPositiveAxisBound (bounded_iff_scalar_le)
open GaussianPositiveRealArithmetic (positive_embed)
open RationalGaussianEmbedding (embed embed_canonical scalarZero subst_embed)
open GaussianRationalL1 (nonnegative_of_lower nonnegative_of_representation)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open RationalArgmin (rationalLE rationalLE_congr eq_le transitive)
open RationalArithmetic (multiply multiply_monotone recode recode_equal subst_multiply)
open RationalConvexClockRescale (fraction_rescale)
open RationalConvexSecants (nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteSum (sum term)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalNonnegativeFiniteSums (sum_nonnegative)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaMarkedEnvelope (lower bracket subst_lower)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaTailIntegrand (lower_reciprocal_of_norm_bound theta_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem embed_bound_iff (c A B : PTm n) (hc : Γ ⊢[PRAAx] nonnegative c)
    (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] Fm.iff (bounded (embed c) A B) (rationalLE c (fraction A B)) := by
  have hcSign := nonnegative_of_lower _ _ (natCode_nonnegative zero) hc
  have bound := bounded_iff_scalar_le (embed c) A B (embed_canonical c) (positive_embed c hcSign) hB
  have read : Γ ⊢[PRAAx] fstT (embed c) ≐ recode c := fst_pair _ _
  have recodeRead := recode_equal (Γ := Γ) c
  refine .iffI ?_ ?_
  · ipra_enter [h] with [bound, read, recodeRead]
    exact transitive (eq_le recodeRead.eqSymm) (rationalLE_congr read (.eqRefl _) (bound.iffMp h))
  · ipra_enter [h] with [bound, read, recodeRead]
    exact bound.iffMpr (rationalLE_congr read.eqSymm (.eqRefl _) (transitive (eq_le recodeRead) h))

private theorem scalar_inverse_square_tail (f : PTm 2) (L N C x : PTm n)
    (hL : Γ ⊢[PRAAx] le one L)
    (rows : Γ ⊢[PRAAx] nonnegativeRows f N x)
    (caps : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (term f (var 0) (Syn.shift x))
        (fraction (Syn.shift C) (succ (Syn.shift L+var 0)*succ (Syn.shift L+var 0))))) :
    Γ ⊢[PRAAx] rationalLE (sum f N x) (fraction C L) := by
  have gaussian : Γ ⊢[PRAAx] scaledRowsBoundedOn (embedBody f) L N C one x := by
    unfold scaledRowsBoundedOn nonnegativeRows at *
    ipra_enter [hi] with [rows, caps] using [subst_fraction]
    ipra_specialize rows at (var 0) as nonneg with [hi] using [term, nonnegative, Syn.subst_subst]
    ipra_specialize caps at (var 0) as cap with [hi] using [term, subst_fraction, Syn.subst_subst]
    let D := succ (Syn.shift L+var 0)*succ (Syn.shift L+var 0)
    have hD : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx] le one D := by
      ipra_pos using [D]
    have g := (embed_bound_iff (term f (var 0) (Syn.shift x)) (Syn.shift C) D nonneg hD).iffMpr cap
    simp only [embedBody, term, inst2, subst_embed] at g ⊢
    exact bound_congr (.eqRefl _) (.eqRefl _) (one_mul D).eqSymm g
  have result := scaled_tail_bound_on (embedBody f) L N C one x hL (le_refl one) gaussian
  have read := embed_sum (Γ := Γ) f N x
  exact (embed_bound_iff (sum f N x) C L (sum_nonnegative f N x rows) hL).iffMp
    (bound_congr read.eqSymm (.eqRefl _) (one_mul L) result)

def weightedValue (f : PTm 2) (i N prime V j p x z H : PTm n) : PTm n :=
  let U := num 16*V+i
  multiply (fraction one V) (lower (thetaSum f N (succ prime) U V j p x z) V U H)

ipra_subst weightedValue [subst_fraction, subst_thetaSum, subst_lower]

def tailData (N prime V j p x z H : PTm n) : PTm n :=
  pairT (pairT N prime) (pairT (pairT V j) (pairT (pairT p x) (pairT z H)))

ipra_subst tailData

def tailBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := fstT (sndT (sndT (var 1)))
  let e := sndT (sndT (sndT (var 1)))
  weightedValue f (var 0) (fstT a) (sndT a) (fstT b) (sndT b)
    (fstT c) (sndT c) (fstT e) (sndT e)

theorem tail_value_at (f : PTm 2) (i N prime V j p x z H : PTm n) :
    Γ ⊢[PRAAx] term (tailBody f) i (tailData N prime V j p x z H) ≐
      weightedValue f i N prime V j p x z H := by
  simp only [term, tailBody, inst2, tailData, subst_weightedValue,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp

private theorem weighted_value_bound (f : PTm 2) (i N prime V j p x z H C : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (cap :
      let U := num 16*V+i
      Γ ⊢[PRAAx] bounded (thetaSum f N (succ prime) U V j p x z) (C*(V*V)) (U*U)) :
    let U := num 16*V+i
    Γ ⊢[PRAAx] nonnegative (weightedValue f i N prime V j p x z H) ⋏
      rationalLE (weightedValue f i N prime V j p x z H) (fraction (C*V) (U*U)) := by
  intro U
  let y := thetaSum f N (succ prime) U V j p x z
  have ht : Γ ⊢[PRAAx] le V U := by ipra_le! using [U]
  have hU := le_trans hV ht
  have hD : Γ ⊢[PRAAx] le one (U*U) := by ipra_pos with [hU]
  have root := bracket y V U H hU hH
  have sign := nonnegative_of_representation (fraction one V) one V hV (fraction_represents one V hV)
  have upper := multiply_monotone (fraction one V) _ _ sign
    (lower_reciprocal_of_norm_bound y U V H _ _ hV ht hH hD cap)
  have cancel := (fraction_multiply one V (C*(V*V)) (U*U) hV hD).eqTrans
    ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans (fraction_rescale (C*V) (U*U) V hD hV))
  have nonneg := multiply_monotone (fraction one V) _ _ sign root.andE₁
  have zeroProduct := (fraction_multiply one V zero one hV (le_refl one)).eqTrans
    ((fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans (fraction_rescale zero one V (le_refl one) hV))
  exact .andI
    (rationalLE_congr zeroProduct (.eqRefl _) nonneg)
    (rationalLE_congr (.eqRefl _) cancel upper)

def tailGrid (f : PTm 2) (M N prime V j p x z H : PTm n) : PTm n :=
  sum (tailBody f) M (tailData N prime V j p x z H)

/-- A norm bound on the actual coefficient sum at every tail row. -/
def tailNormBounds (f : PTm 2) (M N prime V j p x z C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    let U := num 16*Syn.shift V+var 0
    bounded (thetaSum f (Syn.shift N) (succ (Syn.shift prime)) U (Syn.shift V)
      (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z))
      (Syn.shift C*(Syn.shift V*Syn.shift V)) (U*U))

ipra_subst tailNormBounds [Syn.subst_shift, Syn.shift_subst, subst_thetaSum]

/-- Sum the original tail observations with a supplied pointwise inverse-square norm envelope. -/
theorem tail_grid_of_norm_bounds (f : PTm 2) (M N prime V j p x z H C : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (bounds : Γ ⊢[PRAAx] tailNormBounds f M N prime V j p x z C) :
    Γ ⊢[PRAAx] rationalLE (tailGrid f M N prime V j p x z H) (fraction C (num 8)) := by
  let L := pred (num 16*V)
  let data := tailData N prime V j p x z H
  have hP : Γ ⊢[PRAAx] le one (num 16*V) := by ipra_pos with [hV]
  have hEight : Γ ⊢[PRAAx] le (num 8*V) L := by
    apply Order.le_of_lt_succ
    exact le_congr (.eqRefl _) (Common.pos_of_one_le hP)
      (by ipra_le! with [hV])
  have hL : Γ ⊢[PRAAx] le one L := le_trans (by ipra_pos with [hV]) hEight
  have paid : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      (nonnegative (term (tailBody f) (var 0) (Syn.shift data)) ⋏
        rationalLE (term (tailBody f) (var 0) (Syn.shift data))
          (fraction (Syn.shift (C*V)) (succ (Syn.shift L+var 0)*succ (Syn.shift L+var 0))))) := by
    ipra_enter [hi] with [hV, hH, bounds, hP] using [L, data, subst_tailData, subst_fraction, subst_tailNormBounds]
    let i : PTm (n+1) := var 0
    let V' := Syn.shift V
    ipra_specialize bounds at i as cap with [hi]
      using [tailNormBounds, subst_thetaSum, Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
    have row := weighted_value_bound f i (Syn.shift N) (Syn.shift prime) V' (Syn.shift j)
      (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift H) (Syn.shift C) hV hH cap
    have read := tail_value_at (Γ := lt i (Syn.shift M) :: Γ.map Fm.shift) f i (Syn.shift N) (Syn.shift prime) V' (Syn.shift j)
      (Syn.shift p) (Syn.shift x) (Syn.shift z) (Syn.shift H)
    have addr : _ ⊢[PRAAx] num 16*V'+i ≐ succ (pred (num 16*V')+i) :=
      (congrAdd (Common.pos_of_one_le hP) (.eqRefl _)).eqTrans (succ_add _ _)
    exact .andI (rationalLE_congr (.eqRefl _) read.eqSymm row.andE₁)
      (rationalLE_congr read.eqSymm (fraction_congr (.eqRefl _) (congrMul addr addr)) row.andE₂)
  have rows : Γ ⊢[PRAAx] nonnegativeRows (tailBody f) M data := by
    unfold nonnegativeRows
    ipra_enter [hi] with [paid]
    ipra_specialize paid at (var 0) as point with [hi] using [nonnegative, term, subst_fraction, Syn.subst_subst]
    exact point.andE₁
  have caps : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      rationalLE (term (tailBody f) (var 0) (Syn.shift data))
        (fraction (Syn.shift (C*V)) (succ (Syn.shift L+var 0)*succ (Syn.shift L+var 0)))) := by
    ipra_enter [hi] with [paid]
    ipra_specialize paid at (var 0) as point with [hi] using [nonnegative, term, subst_fraction, Syn.subst_subst]
    exact point.andE₂
  exact transitive (scalar_inverse_square_tail (tailBody f) L M (C*V) data hL rows caps)
    (fraction_order _ _ _ _ hL (by ipra_pos)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left C hEight)))

/-- Every finite extension of the refined time grid beyond 16 costs at
most 1/4 for one of the two original theta integrands. -/
theorem tail_grid_upper (f : PTm 2) (M N prime V j p x z H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (hj : Γ ⊢[PRAAx] le j one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] rationalLE (tailGrid f M N prime V j p x z H) (fraction one (num 4)) := by
  have norms : Γ ⊢[PRAAx] tailNormBounds f M N prime V j p x z two := by
    unfold tailNormBounds
    ipra_enter [_hi] with [hN, hV, hj, coef] using [subst_unitAmplitudes]
    let U := num 16*Syn.shift V+var 0
    have hU : lt (var 0) (Syn.shift M) :: Γ.map Fm.shift ⊢[PRAAx] le one U := by
      exact le_trans (Common.one_le_mul (num 16) (Syn.shift V) (by ipra_pos) hV) (le_add_right _ _)
    exact theta_bound f (Syn.shift N) (succ (Syn.shift prime)) U (Syn.shift V) (Syn.shift j)
      (Syn.shift p) (Syn.shift x) (Syn.shift z) hN hU hV hj coef
  have read : Γ ⊢[PRAAx] fraction two (num 8) ≐ fraction one (num 4) :=
    (fraction_congr (by ipra_ring) (by ipra_ring)).eqTrans (fraction_rescale one (num 4) two (by ipra_pos) (by ipra_pos))
  exact rationalLE_congr (.eqRefl _) read (tail_grid_of_norm_bounds f M N prime V j p x z H two hV hH norms)

#print axioms tail_grid_of_norm_bounds
#print axioms tail_grid_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTailQuadrature
