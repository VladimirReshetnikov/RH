import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicCompanionAction

/-!
# The literal cyclic basis of the scalar monic companion matrix

The stages starting from the constant polynomial one give successive
basis vectors in descending coefficient order. At the first wrap,
the vector is the negative of the nonleading monic coefficients.
-/


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianMonicCyclicBasis

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalHorner (qzero qadd qmul evaluate hornerF)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qsub_congr qadd_congr)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation singleton_lookup
   constant constant_length constant_evaluation subst_constant)
open GaussianRationalPolynomialBuffers (pad_leading pad_tail)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalLinearProduct (padded padded_inside padded_outside)
open GaussianPolynomialMonicCompanion (rowShape values monicValues values_length subst_values)
open GaussianPolynomialMultiplicationMatrix (stage slot)
open GaussianMonicCompanionAction (scalar_dot multiplication_stage_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitBody : PTm 2 := singleton (delta (succ (var 0)) (var 1))
def unitRows (m : PTm n) : PTm n := sequence unitBody m m
def basis (m j r : PTm n) : PTm n := delta (r+succ j) m
def orbit (F m c x j : PTm n) : PTm n := values (stage F (unitRows m) m zero c j) m x

ipra_subst unitRows
ipra_subst basis
ipra_subst orbit

private theorem delta_congr {a b c d : PTm n} (ha : Γ ⊢[PRAAx] a ≐ b)
    (hc : Γ ⊢[PRAAx] c ≐ d) : Γ ⊢[PRAAx] delta a c ≐ delta b d := by
  ipra_congr (delta (var 0) (var 1) : PTm 2) with [ha, hc]

private theorem unit_row (m r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (unitRows m) r ≐ singleton (delta (succ r) m) := by
  simpa [unitRows,unitBody,inst2] using sequence_decode unitBody (x := m) hr

theorem unit_shape (m : PTm n) : Γ ⊢[PRAAx] rowShape (unitRows m) m zero := by
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_unitRows,length,ConciseIPRA.PTm.subst_zero] using
    (congrFst (unit_row (Syn.shift m) (var 0) Prf.hyp0)).eqTrans (singleton_length _)

/-- Evaluation of each coefficient of the constant unit vector is
independent of the parameter supplied to the companion matrix. -/
theorem unit_entry (m x i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (values (unitRows m) m x) i ≐ delta (succ i) m :=
  (GaussianPolynomialMonicCompanion.values_lookup _ _ _ _ hi).eqTrans
    ((GaussianPolynomialMonicCompanion.evaluation_congr (unit_row m i hi) (.eqRefl x)).eqTrans
      ((singleton_evaluation _ _).eqTrans (recode_eq _ (delta_canonical _ _))))

theorem unit_constant (m x : PTm n) {i : PTm n} (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (values (unitRows m) m x) i ≐ entry (constant qone m) i := by
  refine (unit_entry m x i hi).eqTrans ?_
  have e := Common.pos_of_one_le hm
  refine .orE (lt_or_le i (pred m)) ?_ ?_
  all_goals ipra_branch h with [hi, e]
  · have ne := GaussianRationalMonicReconstruction.different_of_lt
        (lt_congr (.eqRefl (succ i)) e.eqSymm ((succ_monus_succ _ _).eqTrans h))
    exact (delta_unequal _ _ ne).eqTrans (pad_leading _ _ _ h).eqSymm
  · have pos : le (pred m) i :: Γ ⊢[PRAAx] i ≐ pred m :=
      le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans (lt_congr (.eqRefl _) e hi)) h
    refine (delta_equal _ _ ((congrSucc pos).eqTrans e.eqSymm)).eqTrans (Prf.eqSymm ?_)
    exact (entry_congr (.eqRefl _) (pos.eqTrans (add_zero _).eqSymm)).eqTrans
      ((pad_tail _ _ _ (lt_congr (.eqRefl zero) (singleton_length _).eqSymm (le_refl one))).eqTrans
        (singleton_lookup _))

/-- The initial polynomial evaluates to one at every Gaussian input. -/
theorem unit_evaluation (m x z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] evaluate (values (unitRows m) m x) z ≐ qone := by
  refine (congrAp3 hornerF (values_length _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans ?_
  refine (GaussianRationalLinearProduct.horner_ext (values (unitRows m) m x) (constant qone m) z m m ?_ (le_refl _)).eqTrans ?_
  · ipra_enter [hi] with [hm] using [subst_entry, subst_values, subst_unitRows,
      subst_constant, GaussianRationalSyntheticDivision.subst_qone]
    exact unit_constant _ _ hm hi
  · exact (congrAp3 hornerF (constant_length _ _ hm).eqSymm (.eqRefl _) (.eqRefl _)).eqTrans
      ((constant_evaluation _ _ _).eqTrans (recode_eq _ qone_canonical))

#print axioms unit_evaluation

theorem orbit_zero (F m c x r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (orbit F m c x zero) r ≐ basis m zero r :=
  (entry_congr (GaussianPolynomialMonicCompanion.values_congr
      (GaussianPolynomialMultiplicationMatrix.stage_zero F (unitRows m) m zero c) (.eqRefl m) (.eqRefl x)) (.eqRefl r)).eqTrans
    ((GaussianPolynomialMultiplicationMatrix.normalized_values_entry (unitRows m) m r x hr).eqTrans
      ((unit_entry m x r hr).eqTrans
        (delta_congr (a := succ r) (b := r+succ zero) (by ipra_ring) (.eqRefl m))))

/-- Same cyclic orbit of the already-certified matrix, in two-coordinate
form convenient for proving which basis vector is reached. -/
theorem orbit_succ (F m c x j r : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (orbit F m c x (succ j)) r ≐
      qsub (padded (orbit F m c x j) m (succ r))
        (qmul (entry (orbit F m c x j) zero) (entry (monicValues F m x) (succ r))) := by
  let R := orbit F m c x j
  refine (multiplication_stage_succ F (unitRows m) m zero c j x r hm hF (unit_shape m) hr).eqTrans
    ((scalar_dot (monicValues F m x) (GaussianMonicCompanionAction.column R m) m r zero hm hr).eqTrans
      (qsub_congr ?_ (qmul_congr (GaussianMonicCompanionAction.column_lookup R m zero hm) (.eqRefl _))))
  unfold GaussianMonicCompanionAction.next
  exact .orE (lt_or_le (succ r) m)
    ((RationalArithmetic.select_one _ _ _ (AnalyticNumberTheory.Totatives.sg_lt Prf.hyp0)).eqTrans
      ((GaussianMonicCompanionAction.column_lookup R m (succ r) Prf.hyp0).eqTrans (padded_inside _ _ _ Prf.hyp0).eqSymm))
    ((RationalArithmetic.select_zero _ _ _ (AnalyticNumberTheory.Totatives.sg_le Prf.hyp0)).eqTrans (padded_outside _ _ _ Prf.hyp0).eqSymm)

private def atBasis (F m c x j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    entry (orbit (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift j)) (var 0) ≐
      basis (Syn.shift m) (Syn.shift j) (var 0))

private def basisLaw (F m c x j : PTm n) : Fm PTm n := lt j m ⟶ atBasis F m c x j

ipra_subst atBasis [False, Syn.subst_shift, Syn.shift_subst]
ipra_subst basisLaw

private theorem read_basis (F m c x j r : PTm n)
    (h : Γ ⊢[PRAAx] atBasis F m c x j) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (orbit F m c x j) r ≐ basis m j r :=
  .impE (by simpa only [atBasis,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_entry,subst_basis,subst_orbit,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE r) hr

private theorem basis_miss {m j r : PTm n}
    (ne : Γ ⊢[PRAAx] neg (r+succ j ≐ m)) : Γ ⊢[PRAAx] basis m j r ≐ qzero :=
  delta_unequal _ _ ne

private theorem basis_hit {m j r : PTm n}
    (eq : Γ ⊢[PRAAx] r+succ j ≐ m) : Γ ⊢[PRAAx] basis m j r ≐ qone :=
  delta_equal _ _ eq

private theorem basis_step (F m c x j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (h : Γ ⊢[PRAAx] atBasis F m c x j) (hj : Γ ⊢[PRAAx] lt (succ j) m)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx] entry (orbit F m c x (succ j)) r ≐ basis m (succ j) r :=
  (orbit_succ _ _ _ _ _ _ hm hF hr).eqTrans
    ((qsub_congr
      (.orE (lt_or_le (succ r) m)
        ((padded_inside _ _ _ Prf.hyp0).eqTrans ((read_basis F m c x j (succ r) h.wk Prf.hyp0).eqTrans
          (delta_congr (a := succ r+succ j) (b := r+succ (succ j)) (by ipra_ring) (.eqRefl m))))
        ((padded_outside _ _ _ Prf.hyp0).eqTrans (basis_miss (.impI (lt_irrefl m _ (lt_congr (.eqRefl _) Prf.hyp0
          (lt_of_le_of_lt Prf.hyp0 (lt_congr (.eqRefl _) (by ipra_ring : _ ⊢[PRAAx] succ (succ r+j) ≐ r+succ (succ j))
            (Order.lt_succ_of_le (le_add_right (succ r) j))) : le m (succ r) :: Γ ⊢[PRAAx] lt m (r+succ (succ j))).wk)))).eqSymm))
      ((qmul_congr ((read_basis F m c x j zero h hm).eqTrans (basis_miss (.impI
          (lt_irrefl m _ (lt_congr ((by ipra_ring : Γ ⊢[PRAAx] zero+succ j ≐ succ j).eqSymm.wk.eqTrans Prf.hyp0) (.eqRefl _) hj.wk)))))
        (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_left _))).eqTrans
      (GaussianRationalReconstruction.qsub_zero_right _ (delta_canonical _ _)))

private def basisSyntax (F m c x j : PTm n) : BFm n :=
  .imp (.lt j m) (.all m
    (.eq (entry (orbit (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift j)) (var 0))
      (basis (Syn.shift m) (Syn.shift j) (var 0))))

private theorem basis_formula (F m c x j : PTm n) : formula (basisSyntax F m c x j) = basisLaw F m c x j := rfl

private theorem basis_all (F m c x j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] atBasis F m c x j := by
  let A := basisSyntax (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (var 0)
  have all : Γ ⊢[PRAAx] .all (basisLaw (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (var 0)) := by
    rw [← basis_formula]
    refine LeanProofs.IPRA.Foundations.BoundedSyntaxInduction.induction A ?_ ?_
    · simp only [A,basis_formula,subst_basisLaw,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
      refine .impI (.allI (.impI ?_))
      simpa only [Syn.shift, ConciseIPRA.PTm.subst_zero] using
        orbit_zero (Γ := lt (var 0) (Syn.shift m) :: (lt zero m :: Γ).map Fm.shift)
          (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (var 0) Prf.hyp0
    · simp only [A,basis_formula,subst_basisLaw,subst_repl_shift,Syn.subst_var,Syn.repl_zero]
      let IH := basisLaw (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (var 0)
      let Δ := lt (succ (var 0)) (Syn.shift m) :: IH :: Γ.map Fm.shift
      refine .impI (.allI (.impI ?_))
      let E := lt (var 0) (Syn.shift (Syn.shift m)) :: Δ.map Fm.shift
      have j' : E ⊢[PRAAx] lt (succ (var 1)) (Syn.shift (Syn.shift m)) := by
        simpa [E, Δ, Fm.shift, Syn.shift] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (succ (var 0)) (Syn.shift m)).shift.wk
      have ih : E ⊢[PRAAx] basisLaw (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift m))
          (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift x)) (var 1) := by
        simpa only [E, Δ, IH, List.map_cons, Fm.shift, subst_basisLaw, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using (Prf.hyp1 : Δ ⊢[PRAAx] IH).shift.wk
      have mm : E ⊢[PRAAx] le one (Syn.shift (Syn.shift m)) := by
        simpa [E, Δ, Fm.shift, Syn.shift] using (by simpa [Δ, Fm.shift, Syn.shift] using hm.shift.wk.wk : Δ ⊢[PRAAx] le one (Syn.shift m)).shift.wk
      have hhF : E ⊢[PRAAx] rowShape (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift c)) := by
        simpa [E, Δ, Fm.shift, Syn.shift] using (by simpa [Δ, Fm.shift, Syn.shift] using hF.shift.wk.wk : Δ ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c)).shift.wk
      exact basis_step _ _ _ _ _ _ mm hhF (.impE ih (lt_of_le_of_lt (le_succ_self _) j')) j' Prf.hyp0
  exact .impE (by simpa only [subst_basisLaw,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using all.allE j : Γ ⊢[PRAAx] basisLaw F m c x j) hj

theorem orbit_basis (F m c x j r : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hj : Γ ⊢[PRAAx] lt j m) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] entry (orbit F m c x j) r ≐ basis m j r :=
  read_basis _ _ _ _ _ _ (basis_all _ _ _ _ _ hm hF hj) hr


/-- The first wrap around the cyclic basis is exactly the signed list
of original nonleading monic coefficients. -/
theorem orbit_wrap (F m c x r : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (orbit F m c x m) r ≐ qnegative (evaluate (entry F r) x) := by
  let j := pred m
  have size := RationalIntegerNormalization.positive_form hm
  have hj : Γ ⊢[PRAAx] lt j m := lt_congr (.eqRefl _) size.eqSymm (le_refl (succ j))
  have e : Γ ⊢[PRAAx] orbit F m c x m ≐ orbit F m c x (succ j) := by
    ipra_congr (orbit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [Prf.eqRefl F, Prf.eqRefl m, Prf.eqRefl c, Prf.eqRefl x, size]
  exact (entry_congr e (.eqRefl _)).eqTrans ((orbit_succ _ _ _ _ _ _ hm hF hr).eqTrans
    ((qsub_congr (.orE (lt_or_le (succ r) m)
        ((padded_inside _ _ _ Prf.hyp0).eqTrans ((orbit_basis _ _ _ _ _ _ hm.wk hF.wk hj.wk Prf.hyp0).eqTrans
          (basis_miss (.impI (succ_ne_zero (add_right_cancel (Prf.hyp0.eqTrans (size.wk.wk.eqTrans (by ipra_ring)))))))))
        (padded_outside _ _ _ Prf.hyp0))
      ((qmul_congr ((orbit_basis _ _ _ _ _ _ hm hF hj hm).eqTrans
          (basis_hit ((by ipra_ring : Γ ⊢[PRAAx] zero+succ j ≐ succ j).eqTrans size.eqSymm)))
        (GaussianPolynomialMonicCompanion.monic_tail F m x r hr)).eqTrans
        ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
          (GaussianReciprocalHorner.qmul_one_right _ (GaussianRationalHorner.horner_canonical (Γ := Γ) (entry F r) x (length (entry F r))))))).eqTrans
      (GaussianRationalSyntheticDivision.qzero_add _ (GaussianRationalMetric.qnegative_canonical _))))

theorem basis_slot (m k r : PTm n) (hk : Γ ⊢[PRAAx] lt k m) : Γ ⊢[PRAAx]
    basis m (slot m k) r ≐ delta r k := by
  have position : Γ ⊢[PRAAx] k+succ (slot m k) ≐ m :=
    (by unfold slot; ipra_ring : Γ ⊢[PRAAx] k+succ (slot m k) ≐ succ k+monus m (succ k)).eqTrans (eq_add_of_le hk).eqSymm
  exact .orE (eq_or_ne r k)
    ((basis_hit ((congrAdd Prf.hyp0 (.eqRefl (succ (slot m k)))).eqTrans position.wk)).eqTrans (delta_equal _ _ Prf.hyp0).eqSymm)
    ((basis_miss (.impI (.impE Prf.hyp1 (add_right_cancel (Prf.hyp0.eqTrans position.wk.wk.eqSymm))))).eqTrans (delta_unequal _ _ Prf.hyp0).eqSymm)

open GaussianRationalFiniteSum (sum)
open GaussianRationalMatrixFiniteSums (deltaSum)
open GaussianRationalFiberVandermonde (fields productData field_at subst_productData)

private def coeffBody : PTm 2 := evaluate (entry (fstT (var 1)) (var 0)) (sndT (var 1))

private theorem coeff_body_at (F x r : PTm n) : Γ ⊢[PRAAx]
    inst2 coeffBody r (pairT F x) ≐ evaluate (entry F r) x := by
  simp only [coeffBody,inst2,GaussianRationalHorner.subst_evaluate,subst_entry,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact GaussianPolynomialMonicCompanion.evaluation_congr
    (entry_congr (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

def lowerTerm (F x m c r k : PTm n) : PTm n :=
  qmul (entry (orbit F m c x (slot m k)) r) (evaluate (entry F k) x)
ipra_subst lowerTerm

def lowerBody : PTm 2 :=
  lowerTerm (fields (var 1) 0) (fields (var 1) 1) (fields (var 1) 2) (fields (var 1) 3) (fields (var 1) 4) (var 0)

theorem lower_body_at (F x m c r k : PTm n) : Γ ⊢[PRAAx]
    inst2 lowerBody k (productData F x m c r) ≐ lowerTerm F x m c r k := by
  simpa [lowerBody,inst2,GaussianRationalFiberVandermonde.subst_fields] using
    (by
      ipra_congr (lowerTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
        with [field_at F x m c r 0, field_at F x m c r 1, field_at F x m c r 2,
          field_at F x m c r 3, field_at F x m c r 4, Prf.eqRefl k]
      : Γ ⊢[PRAAx] lowerTerm (fields (productData F x m c r) 0) (fields (productData F x m c r) 1)
        (fields (productData F x m c r) 2) (fields (productData F x m c r) 3)
        (fields (productData F x m c r) 4) k ≐ lowerTerm F x m c r k)

private theorem orbit_lower_sum (F m c x r : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    sum lowerBody m (productData F x m c r) ≐ evaluate (entry F r) x := by
  refine Prf.eqTrans ?_ ((GaussianRationalMatrixFiniteSums.sum_delta_canonical _ _ _ _ hr
    (GaussianRationalHorner.canonical_congr (coeff_body_at F x r)
      (GaussianRationalHorner.horner_canonical (Γ := Γ) (entry F r) x (length (entry F r))))).eqTrans (coeff_body_at F x r))
  unfold deltaSum; apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [k] with [hm' := hm, hF' := hF, r' := hr]
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  simpa only [Δ,Syn.shift,subst_productData,subst_pairT] using
    (lower_body_at (Γ := Δ) (Syn.shift F) (Syn.shift x) (Syn.shift m) (Syn.shift c) (Syn.shift r) (var 0)).eqTrans
      ((qmul_congr ((orbit_basis (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x)
          (slot (Syn.shift m) (var 0)) (Syn.shift r) hm' hF' (GaussianPolynomialMultiplicationMatrix.slot_range _ _ k) r').eqTrans (basis_slot _ _ _ k))
        (coeff_body_at (Syn.shift F) (Syn.shift x) (var 0)).eqSymm).eqTrans
        (GaussianRationalMatrixFiniteSums.delta_body_at coeffBody (Syn.shift r) (var 0) (pairT (Syn.shift F) (Syn.shift x))).eqSymm)

def monicAction (F m c x r : PTm n) : PTm n :=
  qadd (entry (orbit F m c x m) r) (sum lowerBody m (productData F x m c r))

/-- Actual companion powers, weighted by the original coefficients,
annihilate the cyclic vector for the constant polynomial one. -/
theorem monic_annihilates_cyclic_basis (F m c x r : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] monicAction F m c x r ≐ qzero :=
  (qadd_congr (orbit_wrap F m c x r hm hF hr) (orbit_lower_sum F m c x r hm hF hr)).eqTrans
    ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans (GaussianCoefficientNormOrder.qsub_self _))


theorem actual_monic_annihilates_cyclic_basis_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (le one (var 1) ⟶ rowShape (var 0) (var 1) (var 2) ⟶ lt (var 4) (var 1) ⟶
        monicAction (var 0) (var 1) (var 2) (var 3) (var 4) ≐ qzero) :=
  closeUniv 5 (.impI (.impI (.impI
    (monic_annihilates_cyclic_basis _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianMonicCyclicBasis
