import IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
import IPRADerivations.Algebra.FiniteAlgebra.RationalVectorSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.InductTactics

/-!
# Bilinearity and finite-sum intertwining for rational finite-algebra products

Proves exact canonical-code linearity of `rationalCoordinate` and
`rationalProduct` in a finite basis multiplication table `T` of width `m`:

- bounded finite-sum congruence (`rational_sum_congr_bounded`),
- left and right coordinatewise congruence (`rational_coordinate_congr_left`,
  `rational_coordinate_congr_right`),
- right zero annihilation (`rational_coordinate_zero_right`),
- right binary additivity (`rational_coordinate_add_right`),
- right scalar homogeneity (`rational_coordinate_scale_right`,
  `rational_product_scale_right_at`),
- finite-sum and weighted linear-combination intertwining
  (`rational_coordinate_vector_sum_right`, `rational_product_linear_comb_at`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraEmbedding (basisProductEntry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts (subst_data)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add multiply subst_multiply)
open RationalAlgebra (add_congr multiply_congr multiply_add multiply_associative multiply_commutative)
open RationalDivision (multiply_zero_left multiply_zero_right)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open GaussianRationalSyntheticBounds (natCode)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row rowSumBody row_sum_at)
open GaussianRationalFubini (rowBody)
open RationalSumLinearity (scaled_term sum_homogeneous)
open RationalSumAdditivity (added_term sum_additive)
open private rationalBody term term_at from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private data from IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_up_shift {k : ℕ} (σ : Fin n → PTm k) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i => var i.succ) t) =
      Syn.subst (fun i => var i.succ) (Syn.subst σ t) := by
  change Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t)
  rw [Syn.subst_shift, Syn.shift_subst]; simp

private theorem shift_all_entry_eq {m Y Y' : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift Y) (var 0) ≐ entry (Syn.shift Y') (var 0))) :
    (Γ.map Fm.shift) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      entry (Syn.shift (Syn.shift Y)) (var 0) ≐ entry (Syn.shift (Syn.shift Y')) (var 0)) := by
  simpa only [Fm.shift, Syn.shift, Fm.subst_all, Fm.subst_imp, subst_lt, Fm.subst_eq, subst_entry,
    Syn.subst_var, Syn.up_zero, subst_up_shift] using h.shift

private theorem multiply_add_right (a b c : PTm n) :
    Γ ⊢[PRAAx] multiply (add a b) c ≐ add (multiply a c) (multiply b c) :=
  (multiply_commutative _ _).eqTrans ((multiply_add c a b).eqTrans
    (add_congr (multiply_commutative c a) (multiply_commutative c b)))

private theorem multiply_left_swap (a b c : PTm n) :
    Γ ⊢[PRAAx] multiply a (multiply b c) ≐ multiply b (multiply a c) :=
  (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative a b) (.eqRefl c)).eqTrans
      (multiply_associative _ _ _))

private theorem natCode_zero_eq_scalarZero :
    Γ ⊢[PRAAx] natCode (zero : PTm n) ≐ scalarZero := by
  refine (RationalIntegerNormalization.normalize_integer (ZT.ofNat zero) (ZT.natLit 0) one
    (le_refl one) ?_).eqTrans RationalGaussianRealPart.scalar_zero_integer.eqSymm
  apply ZT.derive
  simp [ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_natLit]

private theorem congr_rationalCoordinate {T T' m m' X X' Y Y' l l' : PTm n}
    (hT : Γ ⊢[PRAAx] T ≐ T') (hm : Γ ⊢[PRAAx] m ≐ m')
    (hX : Γ ⊢[PRAAx] X ≐ X') (hY : Γ ⊢[PRAAx] Y ≐ Y') (hl : Γ ⊢[PRAAx] l ≐ l') :
    Γ ⊢[PRAAx] rationalCoordinate T m X Y l ≐ rationalCoordinate T' m' X' Y' l' := by
  ipra_congr (rationalCoordinate (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hT, hm, hX, hY, hl] using [subst_rationalCoordinate]

/-- Two bounded rational finite sums of equal length agree literally whenever
their summands agree on every index `i < N`. -/
theorem rational_sum_congr_bounded (P Q : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 P (var 0) (Syn.shift x) ≐ inst2 Q (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] sum P N x ≐ sum Q N y := by
  ipra_induct_upto N using [subst_sum]
  · exact (RationalGaussianRealPart.rational_sum_zero P x).eqTrans
      (RationalGaussianRealPart.rational_sum_zero Q y).eqSymm
  · ipra_step [ih, hi] using [subst_sum]
    exact (RationalFiniteSum.sum_succ P _ _).eqTrans
      ((add_congr ih (h.allOpen.wk.wk.impE hi)).eqTrans
        (RationalFiniteSum.sum_succ Q _ _).eqSymm)

private theorem row_congr_right (T m X Y Y' i l : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift Y) (var 0) ≐ entry (Syn.shift Y') (var 0))) :
    Γ ⊢[PRAAx] row rationalBody i m (data T X Y l) ≐
      row rationalBody i m (data T X Y' l) := by
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT, subst_data]
  exact (term_at _ _ _ _ (var 0) _).eqTrans
    ((multiply_congr (multiply_congr (.eqRefl _) (h.allOpen.wk.impE hj)) (.eqRefl _)).eqTrans
      (term_at _ _ _ _ (var 0) _).eqSymm)

/-- `rationalCoordinate` is invariant under coordinatewise equality on all live
entries of the right factor `Y`. -/
theorem rational_coordinate_congr_right (T m X Y Y' l : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift Y) (var 0) ≐ entry (Syn.shift Y') (var 0))) :
    Γ ⊢[PRAAx] rationalCoordinate T m X Y l ≐ rationalCoordinate T m X Y' l := by
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT, subst_data]
  exact (row_sum_at rationalBody (var 0) _ _).eqTrans
    ((row_congr_right _ _ _ _ _ (var 0) _ (shift_all_entry_eq h).wk).eqTrans
      (row_sum_at rationalBody (var 0) _ _).eqSymm)

private theorem row_congr_left (T m X X' Y i l : PTm n)
    (ex : Γ ⊢[PRAAx] entry X i ≐ entry X' i) :
    Γ ⊢[PRAAx] row rationalBody i m (data T X Y l) ≐
      row rationalBody i m (data T X' Y l) := by
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] with [ex] using [subst_pairT, subst_data]
  exact (term_at _ _ _ _ (var 0) _).eqTrans
    ((multiply_congr (multiply_congr ex (.eqRefl _)) (.eqRefl _)).eqTrans
      (term_at _ _ _ _ (var 0) _).eqSymm)

/-- `rationalCoordinate` is invariant under coordinatewise equality on all live
entries of the left factor `X`. -/
theorem rational_coordinate_congr_left (T m X X' Y l : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift X) (var 0) ≐ entry (Syn.shift X') (var 0))) :
    Γ ⊢[PRAAx] rationalCoordinate T m X Y l ≐ rationalCoordinate T m X' Y l := by
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT, subst_data]
  exact (row_sum_at rationalBody (var 0) _ _).eqTrans
    ((row_congr_left _ _ _ _ _ (var 0) _ (h.allOpen.wk.impE hi)).eqTrans
      (row_sum_at rationalBody (var 0) _ _).eqSymm)

private theorem row_zero_right (T m X i l : PTm n) :
    Γ ⊢[PRAAx] row rationalBody i m (data T X (rationalZero m) l) ≐ scalarZero := by
  refine RationalSumZero.sum_of_zero _ _ _ ?_
  ipra_enter [hj] using [subst_pairT, subst_data, subst_rationalZero, subst_scalarZero]
  refine (term_at _ _ _ _ (var 0) _).eqTrans ?_
  have hz := (rational_zero_at (Syn.shift m) (var 0) hj).eqTrans natCode_zero_eq_scalarZero
  exact (multiply_congr ((multiply_congr (.eqRefl _) hz).eqTrans (multiply_zero_right _))
    (.eqRefl _)).eqTrans (multiply_zero_left _)

/-- Multiplying on the right by the zero vector gives canonical `scalarZero` at
every coordinate. -/
theorem rational_coordinate_zero_right (T m X l : PTm n) :
    Γ ⊢[PRAAx] rationalCoordinate T m X (rationalZero m) l ≐ scalarZero := by
  refine RationalSumZero.sum_of_zero _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT, subst_data, subst_rationalZero, subst_scalarZero]
  exact (row_sum_at rationalBody (var 0) _ _).eqTrans (row_zero_right _ _ _ _ _)

private theorem row_body_eq (T X Y i j l : PTm n) :
    Γ ⊢[PRAAx] inst3 rationalBody (fstT (pairT i (data T X Y l))) j (sndT (pairT i (data T X Y l))) ≐
      multiply (multiply (entry X i) (entry Y j)) (natCode (basisProductEntry T i j l)) := by
  simpa only [term] using term_at (Γ := Γ) T X Y i j l

private theorem added_row_term (a : PTm 3) (j z₁ z₂ : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.term (RationalSumAdditivity.addedBody (rowBody a) (rowBody a)) j (pairT z₁ z₂) ≐
      add (inst3 a (fstT z₁) j (sndT z₁)) (inst3 a (fstT z₂) j (sndT z₂)) := by
  refine (added_term (rowBody a) (rowBody a) j z₁ z₂).eqTrans ?_
  change Γ ⊢[PRAAx] add (inst2 (rowBody a) j z₁) (inst2 (rowBody a) j z₂) ≐ _
  rw [GaussianRationalFubini.row_body_at, GaussianRationalFubini.row_body_at]
  exact .eqRefl _

private theorem scaled_row_term (a : PTm 3) (j c z : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.term (RationalSumLinearity.scaledBody (rowBody a)) j (pairT c z) ≐
      multiply c (inst3 a (fstT z) j (sndT z)) := by
  refine (scaled_term (rowBody a) j c z).eqTrans ?_
  change Γ ⊢[PRAAx] multiply c (inst2 (rowBody a) j z) ≐ _
  rw [GaussianRationalFubini.row_body_at]
  exact .eqRefl _

private theorem row_add_right (T m X Y Z i l : PTm n) :
    Γ ⊢[PRAAx] row rationalBody i m (data T X (rationalAdd m Y Z) l) ≐
      add (row rationalBody i m (data T X Y l)) (row rationalBody i m (data T X Z l)) := by
  refine Prf.eqTrans ?_ (sum_additive _ _ m _ _)
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT, subst_data, subst_rationalAdd]
  refine (row_body_eq _ _ _ _ (var 0) _).eqTrans (Prf.eqTrans ?_
    (added_row_term rationalBody (var 0)
      (pairT (Syn.shift i) (data (Syn.shift T) (Syn.shift X) (Syn.shift Y) (Syn.shift l)))
      (pairT (Syn.shift i) (data (Syn.shift T) (Syn.shift X) (Syn.shift Z) (Syn.shift l)))).eqSymm)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let b := natCode (basisProductEntry (Syn.shift T) (Syn.shift i) (var 0) (Syn.shift l))
  have step0 : Δ ⊢[PRAAx]
      multiply (multiply (entry (Syn.shift X) (Syn.shift i))
        (entry (rationalAdd (Syn.shift m) (Syn.shift Y) (Syn.shift Z)) (var 0))) b ≐
      multiply (multiply (entry (Syn.shift X) (Syn.shift i))
        (add (entry (Syn.shift Y) (var 0)) (entry (Syn.shift Z) (var 0)))) b :=
    multiply_congr (multiply_congr (.eqRefl _) (rational_add_at (Syn.shift m) (Syn.shift Y) (Syn.shift Z) (var 0) hj)) (.eqRefl b)
  have step1 : Δ ⊢[PRAAx]
      multiply (multiply (entry (Syn.shift X) (Syn.shift i))
        (add (entry (Syn.shift Y) (var 0)) (entry (Syn.shift Z) (var 0)))) b ≐
      multiply (add (multiply (entry (Syn.shift X) (Syn.shift i)) (entry (Syn.shift Y) (var 0)))
        (multiply (entry (Syn.shift X) (Syn.shift i)) (entry (Syn.shift Z) (var 0)))) b :=
    multiply_congr (multiply_add (entry (Syn.shift X) (Syn.shift i))
      (entry (Syn.shift Y) (var 0)) (entry (Syn.shift Z) (var 0))) (.eqRefl b)
  have step2 : Δ ⊢[PRAAx]
      multiply (add (multiply (entry (Syn.shift X) (Syn.shift i)) (entry (Syn.shift Y) (var 0)))
        (multiply (entry (Syn.shift X) (Syn.shift i)) (entry (Syn.shift Z) (var 0)))) b ≐
      add (multiply (multiply (entry (Syn.shift X) (Syn.shift i)) (entry (Syn.shift Y) (var 0))) b)
        (multiply (multiply (entry (Syn.shift X) (Syn.shift i)) (entry (Syn.shift Z) (var 0))) b) :=
    (multiply_commutative _ b).eqTrans
      ((multiply_add b _ _).eqTrans (add_congr (multiply_commutative b _) (multiply_commutative b _)))
  exact step0.eqTrans (step1.eqTrans (step2.eqTrans (add_congr
    (row_body_eq (Syn.shift T) (Syn.shift X) (Syn.shift Y) (Syn.shift i) (var 0) (Syn.shift l)).eqSymm
    (row_body_eq (Syn.shift T) (Syn.shift X) (Syn.shift Z) (Syn.shift i) (var 0) (Syn.shift l)).eqSymm)))

/-- Right additivity of `rationalCoordinate` with respect to `rationalAdd`. -/
theorem rational_coordinate_add_right (T m X Y Z l : PTm n) :
    Γ ⊢[PRAAx] rationalCoordinate T m X (rationalAdd m Y Z) l ≐
      add (rationalCoordinate T m X Y l) (rationalCoordinate T m X Z l) := by
  refine Prf.eqTrans ?_ (sum_additive (rowSumBody rationalBody) (rowSumBody rationalBody) m
    (pairT m (data T X Y l)) (pairT m (data T X Z l)))
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT, subst_data, subst_rationalAdd]
  refine (row_sum_at rationalBody (var 0) _ _).eqTrans ?_
  exact (row_add_right _ _ _ _ _ (var 0) _).eqTrans
    ((add_congr (row_sum_at rationalBody (var 0) _ _).eqSymm
      (row_sum_at rationalBody (var 0) _ _).eqSymm).eqTrans
      (added_term (rowSumBody rationalBody) (rowSumBody rationalBody) (var 0)
        (pairT (Syn.shift m) (data (Syn.shift T) (Syn.shift X) (Syn.shift Y) (Syn.shift l)))
        (pairT (Syn.shift m) (data (Syn.shift T) (Syn.shift X) (Syn.shift Z) (Syn.shift l)))).eqSymm)

private theorem row_scale_right (T m c X Y i l : PTm n) :
    Γ ⊢[PRAAx] row rationalBody i m (data T X (rationalScale m c Y) l) ≐
      multiply c (row rationalBody i m (data T X Y l)) := by
  refine Prf.eqTrans ?_ (sum_homogeneous (rowBody rationalBody) m c
    (pairT i (data T X Y l)))
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT, subst_data, subst_rationalScale]
  refine (row_body_eq _ _ _ _ (var 0) _).eqTrans (Prf.eqTrans ?_
    (scaled_row_term rationalBody (var 0) (Syn.shift c)
      (pairT (Syn.shift i) (data (Syn.shift T) (Syn.shift X) (Syn.shift Y) (Syn.shift l)))).eqSymm)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let b := natCode (basisProductEntry (Syn.shift T) (Syn.shift i) (var 0) (Syn.shift l))
  have step0 : Δ ⊢[PRAAx]
      multiply (multiply (entry (Syn.shift X) (Syn.shift i))
        (entry (rationalScale (Syn.shift m) (Syn.shift c) (Syn.shift Y)) (var 0))) b ≐
      multiply (multiply (entry (Syn.shift X) (Syn.shift i))
        (multiply (Syn.shift c) (entry (Syn.shift Y) (var 0)))) b :=
    multiply_congr (multiply_congr (.eqRefl _) (rational_scale_at (Syn.shift m) (Syn.shift c) (Syn.shift Y) (var 0) hj)) (.eqRefl b)
  have step1 : Δ ⊢[PRAAx]
      multiply (multiply (entry (Syn.shift X) (Syn.shift i))
        (multiply (Syn.shift c) (entry (Syn.shift Y) (var 0)))) b ≐
      multiply (multiply (Syn.shift c)
        (multiply (entry (Syn.shift X) (Syn.shift i)) (entry (Syn.shift Y) (var 0)))) b :=
    multiply_congr ((multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative _ (Syn.shift c)) (.eqRefl _)).eqTrans
        (multiply_associative _ _ _))) (.eqRefl b)
  exact step0.eqTrans (step1.eqTrans ((multiply_associative _ _ _).eqTrans
    (multiply_congr (.eqRefl (Syn.shift c))
      (row_body_eq (Syn.shift T) (Syn.shift X) (Syn.shift Y) (Syn.shift i) (var 0) (Syn.shift l)).eqSymm)))

/-- Right scalar homogeneity of `rationalCoordinate` with respect to `rationalScale`. -/
theorem rational_coordinate_scale_right (T m c X Y l : PTm n) :
    Γ ⊢[PRAAx] rationalCoordinate T m X (rationalScale m c Y) l ≐
      multiply c (rationalCoordinate T m X Y l) := by
  refine Prf.eqTrans ?_ (sum_homogeneous (rowSumBody rationalBody) m c (pairT m (data T X Y l)))
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT, subst_data, subst_rationalScale]
  refine (row_sum_at rationalBody (var 0) _ _).eqTrans ?_
  exact (row_scale_right _ _ _ _ _ (var 0) _).eqTrans
    ((multiply_congr (.eqRefl _) (row_sum_at rationalBody (var 0) _ _).eqSymm).eqTrans
      (scaled_term (rowSumBody rationalBody) (var 0) (Syn.shift c)
        (pairT (Syn.shift m) (data (Syn.shift T) (Syn.shift X) (Syn.shift Y) (Syn.shift l)))).eqSymm)

/-- Scalar homogeneity of `rationalProduct` on every live coordinate `l < m`. -/
theorem rational_product_scale_right_at (T m c X Y l : PTm n)
    (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (rationalProduct T m X (rationalScale m c Y)) l ≐
      multiply c (entry (rationalProduct T m X Y) l) :=
  (rational_product_at T m X (rationalScale m c Y) l hl).eqTrans
    ((rational_coordinate_scale_right T m c X Y l).eqTrans
      (multiply_congr (.eqRefl c) (rational_product_at T m X Y l hl).eqSymm))

/-- Term body representing `rationalCoordinate T m X (f i x) l` for a vector
sequence `f : PTm 2` paired with `productCoordData T m X l x`. -/
def productCoordSummand (f : PTm 2) : PTm 2 :=
  rationalCoordinate (fstT (fstT (var 1))) (fstT (sndT (fstT (var 1))))
    (fstT (sndT (sndT (fstT (var 1))))) (inst2 f (var 0) (sndT (var 1)))
    (sndT (sndT (sndT (fstT (var 1)))))

/-- Packed parameter tuple `(T, m, X, l, x)` consumed by `productCoordSummand`. -/
def productCoordData (T m X l x : PTm n) : PTm n :=
  pairT (pairT T (pairT m (pairT X l))) x

ipra_subst productCoordData [subst_pairT]

private theorem product_coord_summand_at (f : PTm 2) (T m X l x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (productCoordSummand f) i (productCoordData T m X l x) ≐
      rationalCoordinate T m X (inst2 f i x) l := by
  let p := productCoordData T m X l x
  have htop : Γ ⊢[PRAAx] fstT p ≐ pairT T (pairT m (pairT X l)) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] sndT p ≐ x := snd_pair _ _
  have hT : Γ ⊢[PRAAx] fstT (fstT p) ≐ T := (congrFst htop).eqTrans (fst_pair _ _)
  have hmid : Γ ⊢[PRAAx] sndT (fstT p) ≐ pairT m (pairT X l) :=
    (congrSnd htop).eqTrans (snd_pair _ _)
  have hm : Γ ⊢[PRAAx] fstT (sndT (fstT p)) ≐ m := (congrFst hmid).eqTrans (fst_pair _ _)
  have hXl : Γ ⊢[PRAAx] sndT (sndT (fstT p)) ≐ pairT X l :=
    (congrSnd hmid).eqTrans (snd_pair _ _)
  have hX : Γ ⊢[PRAAx] fstT (sndT (sndT (fstT p))) ≐ X :=
    (congrFst hXl).eqTrans (fst_pair _ _)
  have hl : Γ ⊢[PRAAx] sndT (sndT (sndT (fstT p))) ≐ l :=
    (congrSnd hXl).eqTrans (snd_pair _ _)
  have hf : Γ ⊢[PRAAx] inst2 f i (sndT p) ≐ inst2 f i x := congrInst2 f (.eqRefl i) hp
  change Γ ⊢[PRAAx] Syn.subst ![i, p] (productCoordSummand f) ≐ _
  simp only [productCoordSummand, subst_rationalCoordinate, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congr_rationalCoordinate hT hm hX hf hl

private def vectorSumCoordLaw (f : PTm 2) (T m X N x l : PTm n) : Fm PTm n :=
  rationalCoordinate T m X (rationalVectorSum f m N x) l ≐
    sum (productCoordSummand f) N (productCoordData T m X l x)

ipra_subst vectorSumCoordLaw [subst_rationalCoordinate, subst_rationalVectorSum, subst_sum,
  subst_productCoordData]

/-- Left multiplication by a fixed element commutes with bounded vector sums of
arbitrary internal length `N`. -/
theorem rational_coordinate_vector_sum_right (f : PTm 2) (T m X N x l : PTm n) :
    Γ ⊢[PRAAx] rationalCoordinate T m X (rationalVectorSum f m N x) l ≐
      sum (productCoordSummand f) N (productCoordData T m X l x) := by
  have hall : Γ ⊢[PRAAx] .all (vectorSumCoordLaw f (Syn.shift T) (Syn.shift m) (Syn.shift X)
      (var 0) (Syn.shift x) (Syn.shift l)) := by
    ipra_qfind [subst_vectorSumCoordLaw]
    · refine (congr_rationalCoordinate (.eqRefl T) (.eqRefl m) (.eqRefl X)
        (rational_vector_sum_zero f m x) (.eqRefl l)).eqTrans ?_
      exact (rational_coordinate_zero_right T m X l).eqTrans
        (RationalGaussianRealPart.rational_sum_zero (productCoordSummand f)
          (productCoordData T m X l x)).eqSymm
    · refine (congr_rationalCoordinate (.eqRefl (Syn.shift T)) (.eqRefl (Syn.shift m))
        (.eqRefl (Syn.shift X))
        (rational_vector_sum_succ f (Syn.shift m) (var 0) (Syn.shift x))
        (.eqRefl (Syn.shift l))).eqTrans ?_
      refine (rational_coordinate_add_right (Syn.shift T) (Syn.shift m) (Syn.shift X)
        (rationalVectorSum f (Syn.shift m) (var 0) (Syn.shift x))
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift l)).eqTrans ?_
      refine (add_congr (Prf.hyp0 : _ ⊢[PRAAx] _)
        (product_coord_summand_at f (Syn.shift T) (Syn.shift m) (Syn.shift X)
          (Syn.shift l) (Syn.shift x) (var 0)).eqSymm).eqTrans ?_
      exact (RationalFiniteSum.sum_succ (productCoordSummand f) (var 0)
        (productCoordData (Syn.shift T) (Syn.shift m) (Syn.shift X) (Syn.shift l)
          (Syn.shift x))).eqSymm
  have res := hall.allE N
  simp only [subst_vectorSumCoordLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at res
  exact res

/-- Scalar-weighted vector summand body `c(i, x) * G(i, x)` paired with
`pairT m x`. -/
def weightedVectorSummand (c G : PTm 2) : PTm 2 :=
  rationalScale (fstT (var 1)) (inst2 c (var 0) (sndT (var 1))) (inst2 G (var 0) (sndT (var 1)))

/-- Scalar-weighted coordinate summand `c(i, x) * (T · A · G(i, x))_l` paired
with `productCoordData T m A l x`. -/
def weightedProductCoordSummand (c G : PTm 2) : PTm 2 :=
  multiply (inst2 c (var 0) (sndT (var 1)))
    (rationalCoordinate (fstT (fstT (var 1))) (fstT (sndT (fstT (var 1))))
      (fstT (sndT (sndT (fstT (var 1))))) (inst2 G (var 0) (sndT (var 1)))
      (sndT (sndT (sndT (fstT (var 1))))))

private theorem weighted_vector_summand_at (c G : PTm 2) (i m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedVectorSummand c G) i (pairT m x) ≐
      rationalScale m (inst2 c i x) (inst2 G i x) := by
  have hm := fst_pair (Γ := Γ) m x
  have hx := snd_pair (Γ := Γ) m x
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT m x] (weightedVectorSummand c G) ≐ _
  simp only [weightedVectorSummand, subst_rationalScale, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rationalScale (var 0) (var 1) (var 2) : PTm 3)
    with [hm, congrInst2 c (.eqRefl i) hx, congrInst2 G (.eqRefl i) hx] using [subst_rationalScale]

private theorem weighted_product_coord_summand_at (c G : PTm 2) (T m A l x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedProductCoordSummand c G) i (productCoordData T m A l x) ≐
      multiply (inst2 c i x) (rationalCoordinate T m A (inst2 G i x) l) := by
  let p := productCoordData T m A l x
  have htop : Γ ⊢[PRAAx] fstT p ≐ pairT T (pairT m (pairT A l)) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] sndT p ≐ x := snd_pair _ _
  have hT : Γ ⊢[PRAAx] fstT (fstT p) ≐ T := (congrFst htop).eqTrans (fst_pair _ _)
  have hmid : Γ ⊢[PRAAx] sndT (fstT p) ≐ pairT m (pairT A l) :=
    (congrSnd htop).eqTrans (snd_pair _ _)
  have hm : Γ ⊢[PRAAx] fstT (sndT (fstT p)) ≐ m := (congrFst hmid).eqTrans (fst_pair _ _)
  have hAl : Γ ⊢[PRAAx] sndT (sndT (fstT p)) ≐ pairT A l :=
    (congrSnd hmid).eqTrans (snd_pair _ _)
  have hA : Γ ⊢[PRAAx] fstT (sndT (sndT (fstT p))) ≐ A :=
    (congrFst hAl).eqTrans (fst_pair _ _)
  have hl : Γ ⊢[PRAAx] sndT (sndT (sndT (fstT p))) ≐ l :=
    (congrSnd hAl).eqTrans (snd_pair _ _)
  have hc : Γ ⊢[PRAAx] inst2 c i (sndT p) ≐ inst2 c i x := congrInst2 c (.eqRefl i) hp
  have hg : Γ ⊢[PRAAx] inst2 G i (sndT p) ≐ inst2 G i x := congrInst2 G (.eqRefl i) hp
  change Γ ⊢[PRAAx] Syn.subst ![i, p] (weightedProductCoordSummand c G) ≐ _
  simp only [weightedProductCoordSummand, subst_multiply, subst_rationalCoordinate, subst_inst2,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact multiply_congr hc (congr_rationalCoordinate hT hm hA hg hl)

/-- Intertwining identity (`rh_carry.tex` §2.3): left multiplication by `A` in
the algebra `T` commutes with any finite rational linear combination
`∑_{i<N} c(i, x) G(i, x)` at every output coordinate `l < m`. -/
theorem rational_product_linear_comb_at (c G : PTm 2) (T m A N x l : PTm n)
    (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (rationalProduct T m A
        (rationalVectorSum (weightedVectorSummand c G) m N (pairT m x))) l ≐
      sum (weightedProductCoordSummand c G) N (productCoordData T m A l x) := by
  refine (rational_product_at T m A _ l hl).eqTrans ?_
  refine (rational_coordinate_vector_sum_right (weightedVectorSummand c G) T m A N (pairT m x) l).eqTrans ?_
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_productCoordData, subst_pairT]
  refine (product_coord_summand_at (weightedVectorSummand c G) (Syn.shift T) (Syn.shift m)
    (Syn.shift A) (Syn.shift l) (pairT (Syn.shift m) (Syn.shift x)) (var 0)).eqTrans ?_
  refine (congr_rationalCoordinate (.eqRefl (Syn.shift T)) (.eqRefl (Syn.shift m))
    (.eqRefl (Syn.shift A))
    (weighted_vector_summand_at c G (var 0) (Syn.shift m) (Syn.shift x))
    (.eqRefl (Syn.shift l))).eqTrans ?_
  refine (rational_coordinate_scale_right (Syn.shift T) (Syn.shift m)
    (inst2 c (var 0) (Syn.shift x)) (Syn.shift A)
    (inst2 G (var 0) (Syn.shift x)) (Syn.shift l)).eqTrans ?_
  exact (weighted_product_coord_summand_at c G (Syn.shift T) (Syn.shift m)
    (Syn.shift A) (Syn.shift l) (Syn.shift x) (var 0)).eqSymm

#print axioms rational_sum_congr_bounded
#print axioms rational_coordinate_congr_right
#print axioms rational_coordinate_congr_left
#print axioms rational_coordinate_zero_right
#print axioms rational_coordinate_add_right
#print axioms rational_coordinate_scale_right
#print axioms rational_product_scale_right_at
#print axioms rational_coordinate_vector_sum_right
#print axioms rational_product_linear_comb_at

end LeanProofs.IPRA.Algebra.FiniteAlgebra
