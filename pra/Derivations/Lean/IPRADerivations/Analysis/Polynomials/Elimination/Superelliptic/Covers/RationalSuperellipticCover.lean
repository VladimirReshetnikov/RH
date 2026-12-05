import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.RationalOriginalSpanMembership
import IPRADerivations.Analysis.Polynomials.Elimination.Superelliptic.Subspaces.RationalSuperellipticSubspace
import IPRADerivations.Foundations.FiniteCoverAssignment
import IPRADerivations.Core.BinderTactics

/-!
# First-cover counting for original rational superelliptic points

Each source family entry is a matrix of original rational rows. The actual
candidate test evaluates the stored weighted monomials on the original
point and tests its original rational span membership. The groups retain
the original point codes in increasing index order.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSuperellipticCover

open_ipra
open GaussianWeightedMonomialBasis (count)
open RationalSuperellipticNormDegree (d pointPowers point_power_at subst_pointPowers)
open RationalSuperellipticSubspace (curveInput curvePoints properSpan pointMembership)
open RationalRowSpanGaussianEmbedding (hasCoefficients subst_hasCoefficients)
open RationalWeightedMonomialEvaluation (vector)
open RationalCurvePointsGaussianEmbedding (distinct distinctFrom distinct_at subst_distinct)
open RationalArgmin (rationalEq rationalEq_congr)
open GaussianRationalFiberGrouping (abscissa ordinate subst_abscissa subst_ordinate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.FiniteCoverAssignment
  (hasCover cover groupBounds group_length index_bound indices_increasing group_lookup group_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def candidate (m e L D g v : PTm n) : PTm n := RationalOriginalSpanMembership.test
  (entry D g) (length (entry D g)) (count m e L) (vector m e L (fstT v) (sndT v))

def data (m e L D : PTm n) : PTm n := pairT m (pairT e (pairT L D))

def testBody : PTm 3 := eqb (candidate (fstT (var 2)) (fstT (sndT (var 2)))
  (fstT (sndT (sndT (var 2)))) (sndT (sndT (sndT (var 2)))) (var 0) (var 1)) one

def family (m e L D : PTm n) : Fm PTm n := .all (lt (var 0) (length (Syn.shift D)) ⟶
  properSpan (entry (Syn.shift D) (var 0)) (length (entry (Syn.shift D) (var 0)))
    (count (Syn.shift m) (Syn.shift e) (Syn.shift L)))

def coveredAt (m e L D v : PTm n) : Fm PTm n := .ex (lt (var 0) (length (Syn.shift D)) ⋏
  hasCoefficients (entry (Syn.shift D) (var 0)) (length (entry (Syn.shift D) (var 0)))
    (count (Syn.shift m) (Syn.shift e) (Syn.shift L))
    (vector (Syn.shift m) (Syn.shift e) (Syn.shift L) (fstT (Syn.shift v)) (sndT (Syn.shift v))))

def covered (m e L P D : PTm n) : Fm PTm n := .all (lt (var 0) (length (Syn.shift P)) ⟶
  coveredAt (Syn.shift m) (Syn.shift e) (Syn.shift L) (Syn.shift D) (entry (Syn.shift P) (var 0)))

def group (m e L P D g : PTm n) : PTm n :=
  Foundations.FiniteCoverAssignment.group testBody P (length D) (data m e L D) g

ipra_subst candidate

ipra_subst data

ipra_subst family [Syn.subst_shift, Syn.shift_subst]

ipra_subst coveredAt [Syn.subst_shift, Syn.shift_subst]

ipra_subst covered [Syn.subst_shift, Syn.shift_subst]

ipra_subst group

private theorem candidate_congr {m m' e e' L L' D D' : PTm n} (g v : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ m') (he : Γ ⊢[PRAAx] e ≐ e') (hL : Γ ⊢[PRAAx] L ≐ L') (hD : Γ ⊢[PRAAx] D ≐ D') :
    Γ ⊢[PRAAx] candidate m e L D g v ≐ candidate m' e' L' D' g v := by
  ipra_congr (candidate (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) with
    [hm, he, hL, hD, .eqRefl g, .eqRefl v] using [GaussianAnnihilatorPolynomial.val_five]

theorem test_body_at (m e L D g v : PTm n) : Γ ⊢[PRAAx]
    inst3 testBody g v (data m e L D) ≐ eqb (candidate m e L D g v) one := by
  have firstTail := snd_pair (Γ := Γ) m (pairT e (pairT L D))
  have lastTail := (congrSnd firstTail).eqTrans (snd_pair e (pairT L D))
  have h := candidate_congr g v (fst_pair m (pairT e (pairT L D)))
    firstTail.fstE lastTail.fstE
    lastTail.sndE
  simpa only [testBody,inst3,subst_eqb,subst_candidate,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,one,ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero,Matrix.head_cons,Matrix.tail_cons,data] using
    Foundations.FiniteFiberGrouping.eqb_congr h (.eqRefl one)

theorem family_at (m e L D g : PTm n) (h : Γ ⊢[PRAAx] family m e L D) (hg : Γ ⊢[PRAAx] lt g (length D)) :
    Γ ⊢[PRAAx] properSpan (entry D g) (length (entry D g)) (count m e L) := by
  ipra_elim h at g with [hg] using [family]

theorem candidate_complete (m e L D g v : PTm n)
    (h : Γ ⊢[PRAAx] hasCoefficients (entry D g) (length (entry D g)) (count m e L) (vector m e L (fstT v) (sndT v))) :
    Γ ⊢[PRAAx] inst3 testBody g v (data m e L D) ≐ one :=
  (test_body_at m e L D g v).eqTrans (eqb_of_eq (RationalOriginalSpanMembership.test_complete _ _ _ _ h))

theorem candidate_sound (m e L D g v : PTm n) (h : Γ ⊢[PRAAx] neg (inst3 testBody g v (data m e L D) ≐ zero)) :
    Γ ⊢[PRAAx] hasCoefficients (entry D g) (length (entry D g)) (count m e L) (vector m e L (fstT v) (sndT v)) := by
  have bit := Foundations.FiniteFiberGrouping.equality_of_nonzero_eqb
    (.impI (.impE h.wk ((test_body_at m e L D g v).wk.eqTrans Prf.hyp0)))
  exact (RationalOriginalSpanMembership.test_iff _ _ _ _).iffMp bit

theorem coveredAt_reflected (m e L D v : PTm n) (h : Γ ⊢[PRAAx] coveredAt m e L D v) :
    Γ ⊢[PRAAx] hasCover testBody (length D) v (data m e L D) := by
  refine .exE h ?_
  simp only [Fm.shift, Foundations.FiniteCoverAssignment.subst_hasCover, subst_length, subst_data]
  refine .exI (var 0) ?_
  simp only [Fm.subst_and, subst_lt, subst_neg, Fm.subst_eq, subst_inst3, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero]
  exact .andI (.andE₁ Prf.hyp0) (.impI (succ_ne_zero
    ((candidate_complete _ _ _ _ _ _ (.andE₂ Prf.hyp0)).wk.eqSymm.eqTrans Prf.hyp0)))

theorem covered_at (m e L P D i : PTm n) (h : Γ ⊢[PRAAx] covered m e L P D) (hi : Γ ⊢[PRAAx] lt i (length P)) :
    Γ ⊢[PRAAx] coveredAt m e L D (entry P i) := by
  ipra_elim h at i with [hi] using [covered]

theorem generic_cover (m e L P D : PTm n) (h : Γ ⊢[PRAAx] covered m e L P D) : Γ ⊢[PRAAx]
    cover testBody P (length D) (data m e L D) := by
  ipra_enter [hi] with [h]
  exact coveredAt_reflected _ _ _ _ _ (covered_at _ _ _ _ _ (var 0) h hi)

def first (m e L P D i : PTm n) : PTm n :=
  Foundations.FiniteCoverAssignment.label testBody P (length D) (data m e L D) i

theorem first_correct (m e L P D i : PTm n) (h : Γ ⊢[PRAAx] covered m e L P D)
    (hi : Γ ⊢[PRAAx] lt i (length P)) : Γ ⊢[PRAAx]
    lt (first m e L P D i) (length D) ⋏ hasCoefficients (entry D (first m e L P D i))
      (length (entry D (first m e L P D i))) (count m e L) (vector m e L (abscissa P i) (ordinate P i)) := by
  have hit := Foundations.FiniteCoverAssignment.cover_label testBody P (length D) (data m e L D) i
    (generic_cover _ _ _ _ _ h) hi
  exact .andI (.andE₁ hit) (candidate_sound _ _ _ _ (first m e L P D i) (entry P i) (.andE₂ hit))

theorem first_least (m e L P D i g : PTm n)
    (h : Γ ⊢[PRAAx] hasCoefficients (entry D g) (length (entry D g)) (count m e L)
      (vector m e L (abscissa P i) (ordinate P i))) : Γ ⊢[PRAAx] le (first m e L P D i) g := by
  have hit := candidate_complete m e L D g (entry P i) h
  exact Foundations.FiniteCoverAssignment.assigned_least testBody (length D) (entry P i) (data m e L D) g
    (.impI (succ_ne_zero (hit.wk.eqSymm.eqTrans Prf.hyp0)))

theorem group_membership (m e L P D g : PTm n) (h : Γ ⊢[PRAAx] covered m e L P D) : Γ ⊢[PRAAx]
    pointMembership m e L (group m e L P D g) (entry D g) (length (entry D g)) := by
  ipra_enter [hi] with [h] using [abscissa, ordinate]
  exact candidate_sound _ _ _ _ _ _ (group_test testBody _ _ _ _ (var 0)
    (generic_cover _ _ _ _ _ h)
    (lt_congr (.eqRefl (var 0)) (group_length testBody _ _ _ _) hi))

private theorem group_power_at (f m e L P D g i : PTm n) (h : Γ ⊢[PRAAx] pointPowers f m P)
    (hi : Γ ⊢[PRAAx] lt i (length (group m e L P D g))) : Γ ⊢[PRAAx]
    rationalEq (RationalScalarPowerGaussianEmbedding.power (ordinate (group m e L P D g) i) m)
      (RationalPolynomialGaussianEmbedding.evaluate f (abscissa (group m e L P D g) i)) := by
  let payload := data m e L D
  have hb := lt_congr (.eqRefl i) (group_length testBody P (length D) payload g) hi
  have eq := group_lookup testBody P (length D) payload g i hb
  have original := point_power_at f m P _ h (index_bound testBody P (length D) payload g i hb)
  have py := congrAp2 RationalScalarPowerGaussianEmbedding.powerF (.eqRefl m) (congrSnd eq)
  have px := congrAp3 RationalPolynomialGaussianEmbedding.hornerF (.eqRefl (length f)) (.eqRefl f) (congrFst eq)
  exact rationalEq_congr py.eqSymm px.eqSymm original

theorem group_powers (f m e L P D g : PTm n) (h : Γ ⊢[PRAAx] pointPowers f m P) :
    Γ ⊢[PRAAx] pointPowers f m (group m e L P D g) := by
  ipra_enter [hi] with [h]
  exact group_power_at _ _ _ _ _ _ _ (var 0) h hi

private theorem group_distinct_at (m e L P D g i j : PTm n) (h : Γ ⊢[PRAAx] distinct P)
    (hi : Γ ⊢[PRAAx] lt i (length (group m e L P D g)))
    (hj : Γ ⊢[PRAAx] lt j (length (group m e L P D g))) (hij : Γ ⊢[PRAAx] lt i j) : Γ ⊢[PRAAx]
    neg (rationalEq (abscissa (group m e L P D g) j) (abscissa (group m e L P D g) i) ⋏
      rationalEq (ordinate (group m e L P D g) j) (ordinate (group m e L P D g) i)) := by
  let payload := data m e L D
  let I := Foundations.FiniteCoverAssignment.indices testBody P (length D) payload g
  have size := group_length (Γ := Γ) testBody P (length D) payload g
  have bi := lt_congr (.eqRefl i) size hi
  have bj := lt_congr (.eqRefl j) size hj
  have ei := group_lookup testBody P (length D) payload g i bi
  have ej := group_lookup testBody P (length D) payload g j bj
  have original := distinct_at P (entry I i) (entry I j) h
    (index_bound testBody P (length D) payload g i bi) (index_bound testBody P (length D) payload g j bj)
    (indices_increasing testBody P (length D) payload g i j hij bj)
  exact .impI (.impE original.wk (.andI
    (rationalEq_congr (congrFst ej.wk) (congrFst ei.wk) (.andE₁ Prf.hyp0))
    (rationalEq_congr (congrSnd ej.wk) (congrSnd ei.wk) (.andE₂ Prf.hyp0))))

theorem group_distinct (m e L P D g : PTm n) (h : Γ ⊢[PRAAx] distinct P) :
    Γ ⊢[PRAAx] distinct (group m e L P D g) := by
  ipra_enter [hi, hj, hij] with [h]
  exact group_distinct_at _ _ _ _ _ _ _ (var 0) h hi hj hij

@[simp] theorem subst_curveInput {q : ℕ} (σ : Fin n → PTm q) (f m c : PTm n) :
    (curveInput f m c).subst σ = curveInput (Syn.subst σ f) (Syn.subst σ m) (Syn.subst σ c) := by
  have hg (u v : PTm n) : Syn.subst σ (gcd u v) = gcd (Syn.subst σ u) (Syn.subst σ v) := by
    simp only [gcd,subst_ex2,ConciseIPRA.PTm.subst_succ]
  simp [curveInput,d,hg]

theorem group_bound (f m c L P D g : PTm n) (hf : Γ ⊢[PRAAx] curveInput f m c)
    (hPoints : Γ ⊢[PRAAx] curvePoints f m P) (hFamily : Γ ⊢[PRAAx] family m (d f c) L D)
    (hCover : Γ ⊢[PRAAx] covered m (d f c) L P D) (hg : Γ ⊢[PRAAx] lt g (length D)) : Γ ⊢[PRAAx]
    le (length (group m (d f c) L P D g)) L :=
  RationalSuperellipticSubspace.point_bound f m c L (group m (d f c) L P D g) (entry D g) (length (entry D g)) hf
    (family_at _ _ _ _ _ hFamily hg) (.andI (group_distinct _ _ _ _ _ _ (.andE₁ hPoints)) (group_powers _ _ _ _ _ _ _ (.andE₂ hPoints)))
    (group_membership _ _ _ _ _ _ hCover)

theorem group_bounds (f m c L P D : PTm n) (hf : Γ ⊢[PRAAx] curveInput f m c)
    (hPoints : Γ ⊢[PRAAx] curvePoints f m P) (hFamily : Γ ⊢[PRAAx] family m (d f c) L D)
    (hCover : Γ ⊢[PRAAx] covered m (d f c) L P D) : Γ ⊢[PRAAx]
    groupBounds testBody P (length D) (data m (d f c) L D) L := by
  ipra_enter [hg] with [hf, hPoints, hFamily, hCover] using [curvePoints, d]
  exact le_congr (group_length testBody _ _ _ (var 0)) (.eqRefl _)
    (group_bound _ _ _ _ _ _ (var 0) hf hPoints hFamily hCover hg)

theorem bound (f m c L P D : PTm n) (hf : Γ ⊢[PRAAx] curveInput f m c)
    (hPoints : Γ ⊢[PRAAx] curvePoints f m P) (hFamily : Γ ⊢[PRAAx] family m (d f c) L D)
    (hCover : Γ ⊢[PRAAx] covered m (d f c) L P D) : Γ ⊢[PRAAx] le (length P) (length D * L) :=
  Foundations.FiniteCoverAssignment.cover_count testBody P (length D) (data m (d f c) L D) L
    (generic_cover _ _ _ _ _ hCover) (group_bounds _ _ _ _ _ _ hf hPoints hFamily hCover)

theorem bound_at_most (f m c L P D M : PTm n) (hf : Γ ⊢[PRAAx] curveInput f m c)
    (hPoints : Γ ⊢[PRAAx] curvePoints f m P) (hFamily : Γ ⊢[PRAAx] family m (d f c) L D)
    (hCover : Γ ⊢[PRAAx] covered m (d f c) L P D) (hM : Γ ⊢[PRAAx] le (length D) M) : Γ ⊢[PRAAx] le (length P) (M * L) :=
  le_trans (bound _ _ _ _ _ _ hf hPoints hFamily hCover) (mul_le_mul_right L hM)

def partition (m e L P D : PTm n) : PTm n := Foundations.FiniteCoverAssignment.run testBody P (length D) (data m e L D)

theorem partition_group (m e L P D g : PTm n) (hg : Γ ⊢[PRAAx] lt g (length D)) : Γ ⊢[PRAAx]
    entry (fstT (partition m e L P D)) g ≐ group m e L P D g :=
  (entry_congr (Foundations.FiniteCoverAssignment.returned_groups testBody P (length D) (data m e L D)) (.eqRefl g)).eqTrans
    (Foundations.FiniteCoverAssignment.groups_lookup testBody P (length D) (data m e L D) g hg)

theorem partition_total (m e L P D : PTm n) (h : Γ ⊢[PRAAx] covered m e L P D) : Γ ⊢[PRAAx]
    sndT (sndT (partition m e L P D)) ≐ length P :=
  Foundations.FiniteCoverAssignment.returned_partition testBody P (length D) (data m e L D) (generic_cover _ _ _ _ _ h)

theorem actual_rational_cover_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (curveInput (var 0) (var 1) (var 2) ⟶ curvePoints (var 0) (var 1) (var 4) ⟶
      family (var 1) (d (var 0) (var 2)) (var 3) (var 5) ⟶
      covered (var 1) (d (var 0) (var 2)) (var 3) (var 4) (var 5) ⟶
      le (length (var 5)) (var 6) ⟶ le (length (var 4)) (var 6 * var 3)) :=
  closeUniv 7 (.impI (.impI (.impI (.impI (.impI
    (bound_at_most _ _ _ _ _ _ _ Prf.hyp0.wk.wk.wk.wk Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))))

theorem actual_rational_cover_partition_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (covered (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      sndT (sndT (partition (var 0) (var 1) (var 2) (var 3) (var 4))) ≐ length (var 3)) :=
  closeUniv 5 (.impI (partition_total _ _ _ _ _ Prf.hyp0))

theorem actual_rational_cover_first_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (covered (var 0) (var 1) (var 2) (var 3) (var 4) ⟶ lt (var 5) (length (var 3)) ⟶
      lt (first (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) (length (var 4)) ⋏
        hasCoefficients (entry (var 4) (first (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)))
          (length (entry (var 4) (first (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))))
          (count (var 0) (var 1) (var 2)) (vector (var 0) (var 1) (var 2) (abscissa (var 3) (var 5)) (ordinate (var 3) (var 5)))) :=
  closeUniv 6 (.impI (.impI (first_correct _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

theorem actual_rational_cover_least_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (hasCoefficients (entry (var 4) (var 6)) (length (entry (var 4) (var 6))) (count (var 0) (var 1) (var 2))
      (vector (var 0) (var 1) (var 2) (abscissa (var 3) (var 5)) (ordinate (var 3) (var 5))) ⟶
        le (first (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) (var 6)) :=
  closeUniv 7 (.impI (first_least _ _ _ _ _ _ _ Prf.hyp0))

theorem actual_rational_cover_group_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (lt (var 5) (length (var 4)) ⟶
      entry (fstT (partition (var 0) (var 1) (var 2) (var 3) (var 4))) (var 5) ≐
        group (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) :=
  closeUniv 6 (.impI (partition_group _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.RationalSuperellipticCover
