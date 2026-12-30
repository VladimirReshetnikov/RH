import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameBounds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularHorner
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.Foundations.FilteredSurjection
import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OffsetOrder

/-! # Finite-field subspaces, Steinitz frame extension, Grassmann identity, and two-flag cell complements in iPRA

General GRH-free module (zero direct or transitive `GRH/` imports; zero `sorryAx`;
standard Lean axioms only) developing concrete linear algebra of subspaces of `𝔽_p^N`
in `PackedRectangle` column coordinates:

1. **Section 1 — Pivot functionals, Steinitz 1-step frame extension & kernel injectivity**:
   - `pivotRow_spec`
   - `dualRow_mul_eq_unit`
   - `steinitz_extend`
   - `frameTest_zero`
   - `frame_of_trivial_kernel`
2. **Section 2 — Framed column spans, subspace closure & greedy basis/complement extension**:
   - `inFrameSpan_iff_coord`
   - `subspace_mul_scalar`
   - `subspace_neg_mem`
   - `subspace_mul_mem`
   - `extendFrameIn_spec`
   - `subspaceBasis_spec`
   - `relativeComplement_spec`
3. **Section 3 — Subspace cardinality, dimension uniqueness, & full frames**:
   - `subspace_card_eq_pw`
   - `frame_dim_unique`
   - `subspace_dim_le_of_subset`
   - `subspace_eq_of_subset_dim_eq`
   - `basisChange_of_full_frame`
4. **Section 4 — Subspace lattice operations, modular law, Grassmann identity & 2D cell complements**:
   - `spanInd_isSubspace`
   - `interInd_isSubspace`
   - `sumInd_isSubspace`
   - `subspace_modular_law`
   - `directSum_frame_of_disjoint`
   - `grassmann_dim_eq`
   - `twoFlag_cell_dim_eq`
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size entry pack agree sameColumn add dot mul unit zero_lt unit_lt unit_at mul_lt mul_at
   add_lt add_at mul_unit unit_mul zero_mul_matrix ext factor_at
   horizontal vertical upperPart lowerPart vertical_lt upperPart_lt lowerPart_lt vertical_parts
   vertical_components vertical_eq vertical_zero horizontal_lt horizontal_parts horizontal_eq
   mul_horizontal_vertical vertical_top vertical_bottom
   sub sub_lt sub_add_left add_sub_left add_exchange
   frameTest frameInverse frameTest_of frameInverse_spec horizontal_frame horizontal_frame_parts
   residual frameResidual residual_kills residual_factor frame_cancel frame_recovers
   leftProduct leftProduct_at dims basisChange reverse_inverse width_le_height
   subst_size subst_entry subst_pack subst_add subst_mul subst_unit subst_sub
   subst_horizontal subst_vertical subst_args subst_dims
   subst_frameTest subst_frameInverse subst_frameResidual subst_basisChange)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse subst_primePowerInverse prime_power_inverse prime_power_inverse_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
  (coef_zero_word padd_neg pneg_lt rem_zero_left)
open LeanProofs.IPRA.Algebra.WordTranslations (minus subst_minus)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (allB all_elim all_intro exB wit ex_intro ex_elim ex_none ex_cases one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank retractsVia rank_eq_via keepsAll rank_of_all)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digit_quotient)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append_quotient digit_before digit_new)
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Search (mu search_minimal search_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private arithmetic, word, and matrix helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_inst_up_shift {k : ℕ} (t : PTm (k + 1)) (u : PTm k) :
    Syn.subst (Syn.inst t)
      (Syn.subst (Syn.up (fun i : Fin k => var i.succ))
        (Syn.subst (fun i : Fin k => var i.succ) u)) =
    Syn.subst (fun i : Fin k => var i.succ) u :=
  (congrArg (Syn.subst (Syn.inst t))
    (Syn.subst_up_shift (fun i : Fin k => var i.succ) u)).trans
    (Syn.subst_inst_shift t (Syn.subst (fun i : Fin k => var i.succ) u))

private theorem subst_inst_up_one {k : ℕ} (u v : PTm k) :
    Syn.subst (Syn.inst v) (Syn.up (Syn.inst u) 1) = u := by
  simp [Syn.up, Syn.inst_zero, Syn.subst_inst_shift]

private theorem subst_inst_up_zero {k : ℕ} (u v : PTm k) :
    Syn.subst (Syn.inst v) (Syn.up (Syn.inst u) 0) = v := rfl

private theorem size_one_eq_pw (p N : PTm n) :
    Γ ⊢[PRAAx] size p N one ≐ pw p N :=
  Common.pw_one (pw p N)

private theorem size_zero_eq_one (p N : PTm n) :
    Γ ⊢[PRAAx] size p N zero ≐ one :=
  pw_zero (pw p N)

private theorem size_zero_rows_eq_one (p k : PTm n) :
    Γ ⊢[PRAAx] size p zero k ≐ one :=
  (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.size_eq p zero k).eqTrans
    ((congrAp2 powF (mul_zero k) (.eqRefl p)).eqTrans (pw_zero p))

private theorem size_one_one_eq_p (p : PTm n) :
    Γ ⊢[PRAAx] size p one one ≐ p :=
  (size_one_eq_pw p one).eqTrans (Common.pw_one p)

private theorem lt_pw_of_lt_size_one {p N v : PTm n}
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    Γ ⊢[PRAAx] lt v (pw p N) :=
  lt_congr (.eqRefl v) (size_one_eq_pw p N) hv

private theorem lt_size_one_of_lt_pw {p N v : PTm n}
    (hv : Γ ⊢[PRAAx] lt v (pw p N)) :
    Γ ⊢[PRAAx] lt v (size p N one) :=
  lt_congr (.eqRefl v) (size_one_eq_pw p N).eqSymm hv

private theorem quo_one_eq (x : PTm n) : Γ ⊢[PRAAx] quo x one ≐ x := by
  have h := (div_mod_unique_at (Γ := Γ) (Common.pos_of_one_le (le_refl one))
    (x := x) (q := x) (r := zero) (by ipra_ring) (le_refl one : Γ ⊢[PRAAx] lt zero one)).andE₁
  exact h

private theorem nat_mul_ne_zero {a b : PTm n}
    (ha : Γ ⊢[PRAAx] neg (a ≐ zero)) (hb : Γ ⊢[PRAAx] neg (b ≐ zero)) :
    Γ ⊢[PRAAx] neg (a * b ≐ zero) :=
  let h1 := Common.one_le_mul a b (OrderTactics.one_le_of_ne_zero ha) (OrderTactics.one_le_of_ne_zero hb)
  .impI (one_ne_zero _ (le_antisymm (le_congr (.eqRefl one) Prf.hyp0 h1.wk) (zero_le one)))

private theorem pw_strict_mono_exp {p a b : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (pw p a) (pw p b) := by
  have hp1 := le_trans Common.one_le_two hp
  have h1 : Γ ⊢[PRAAx] lt (pw p a) (pw p (succ a)) :=
    lt_congr (Common.mul_one_right (pw p a)) (pw_succ p a).eqSymm
      (Order.mul_lt_mul_left (pw_one_le hp1 a) hp)
  exact lt_of_lt_of_le h1 (pw_le_pw_exp hp1 h)

private theorem pw_eq_inj {p a b : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] pw p a ≐ pw p b) :
    Γ ⊢[PRAAx] a ≐ b := by
  ipra_cases (lt_or_le a b) as [hab, hba] with [hp, h]
  · exact lt_irrefl _ _ (lt_congr (.eqRefl _) h.eqSymm (pw_strict_mono_exp hp hab))
  · ipra_cases (lt_or_eq_of_le hba) as [hba', heq] with [hp, h]
    · exact lt_irrefl _ _ (lt_congr (.eqRefl _) h (pw_strict_mono_exp hp hba'))
    · exact heq.eqSymm

private theorem eq_zero_of_lt_one {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) :
    Γ ⊢[PRAAx] a ≐ zero :=
  le_antisymm (Common.le_of_lt_succ h) (zero_le a)

private theorem entry_zero_col {p N v i : PTm n} :
    Γ ⊢[PRAAx] entry p N v i zero ≐ digit p v i := by
  unfold entry
  ipra_rw [zero_mul, zero_add] using [subst_digit]

private theorem entry_congr_mat {p m i j A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] entry p m A i j ≐ entry p m B i j := by
  ipra_rw [h] using [subst_entry]

private theorem frameTest_congr_mat {p t l M M' : PTm n} (h : Γ ⊢[PRAAx] M ≐ M') :
    Γ ⊢[PRAAx] frameTest p t l M ≐ frameTest p t l M' := by
  ipra_rw [h] using [subst_frameTest]

private theorem frameTest_congr_both {p t l₁ l₂ M₁ M₂ : PTm n}
    (hl : Γ ⊢[PRAAx] l₁ ≐ l₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] frameTest p t l₁ M₁ ≐ frameTest p t l₂ M₂ := by
  ipra_rw [hl, hM] using [subst_frameTest]

private theorem minus_lt_size {p m k A : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (minus p (k * m) A) (size p m k) :=
  lt_congr (.eqRefl _)
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.size_eq p m k).eqSymm
    (pneg_lt p (k * m) hp A)

private theorem padd_neg_mat {p m k A : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] add p m k A (minus p (k * m) A) ≐ zero :=
  padd_neg p (k * m) hp A

private theorem one_lt_one : Γ ⊢[PRAAx] lt zero one := by
  change Γ ⊢[PRAAx] le (succ zero) (succ zero)
  exact le_refl (succ zero)

private theorem unit_one_entry_zero {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] entry p one (unit p one) zero zero ≐ one :=
  (unit_at hp one_lt_one one_lt_one).eqTrans (eqb_of_eq (.eqRefl zero))

private theorem unit_one_ne_zero {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] neg (unit p one ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp
  refine .impI ?_
  have he : (unit p one ≐ zero) :: Γ ⊢[PRAAx] entry p one (unit p one) zero zero ≐ one :=
    unit_one_entry_zero hp.wk
  have hz : (unit p one ≐ zero) :: Γ ⊢[PRAAx] entry p one (unit p one) zero zero ≐ zero :=
    (entry_congr_mat Prf.hyp0).eqTrans
      (entry_zero_col.eqTrans (coef_zero_word h1.wk zero))
  exact one_ne_zero _ (he.eqSymm.eqTrans hz)

private theorem neg_one_ne_zero {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] neg (minus p (one * one) (unit p one) ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp
  refine .impI ?_
  have hsum : (minus p (one * one) (unit p one) ≐ zero) :: Γ ⊢[PRAAx]
      add p one one (unit p one) (minus p (one * one) (unit p one)) ≐ zero :=
    padd_neg_mat h1.wk
  have h0 : (minus p (one * one) (unit p one) ≐ zero) :: Γ ⊢[PRAAx] unit p one ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1.wk (unit_lt one h1.wk)).eqSymm.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p one one (.eqRefl _) Prf.hyp0.eqSymm).eqTrans hsum)
  exact (unit_one_ne_zero hp).wk.impE h0

private theorem mul_neg_one_eq_minus {p m k A : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p m k)) :
    Γ ⊢[PRAAx] mul p m k k A (minus p (k * k) (unit p k)) ≐ minus p (k * m) A := by
  have h1 := le_trans Common.one_le_two hp
  have hneg_sum : Γ ⊢[PRAAx] add p k k (unit p k) (minus p (k * k) (unit p k)) ≐ zero :=
    padd_neg_mat h1
  have hsum_zero : Γ ⊢[PRAAx] add p m k A (mul p m k k A (minus p (k * k) (unit p k))) ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p m k (mul_unit hp ha).eqSymm (.eqRefl _)).eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_add m k k A (unit p k) (minus p (k * k) (unit p k)) h1).eqSymm.eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p m k k (.eqRefl A) hneg_sum).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero m k k A h1)))
  have hsub := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p m k hsum_zero (.eqRefl (minus p (k * m) A))
  have hleft : Γ ⊢[PRAAx] add p m k (add p m k A (mul p m k k A (minus p (k * k) (unit p k))))
      (minus p (k * m) A) ≐ mul p m k k A (minus p (k * k) (unit p k)) :=
    sub_add_left A h1 (mul_lt m k k A _ h1)
  have hright : Γ ⊢[PRAAx] add p m k zero (minus p (k * m) A) ≐ minus p (k * m) A :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm m k zero _ h1).eqTrans
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 (minus_lt_size h1))
  exact hleft.eqSymm.eqTrans (hsub.eqTrans hright)

private theorem scalar_entry_eq_self {p x : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hx : Γ ⊢[PRAAx] lt x p) :
    Γ ⊢[PRAAx] entry p one x zero zero ≐ x := by
  refine entry_zero_col.eqTrans ?_
  unfold digit
  exact (congrAp2 remF
    ((congrAp2 quoF (.eqRefl x) (pw_zero p)).eqTrans (quo_one_eq x))
    (.eqRefl p)).eqTrans (rem_of_lt (Common.pos_of_two_le hp) hx)

private theorem unit_one_eq_one {p : PTm n} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] unit p one ≐ one := by
  have h1 := le_trans Common.one_le_two hp
  have h1lt : Γ ⊢[PRAAx] lt one (size p one one) :=
    lt_congr (.eqRefl one) (size_one_one_eq_p p).eqSymm hp
  refine ext h1 (unit_lt one h1) h1lt ?_
  unfold agree sameColumn
  ipra_enter [hj, hi] with [hp, h1] using [subst_entry, subst_unit]
  have hj0 := eq_zero_of_lt_one hj
  have hi0 := eq_zero_of_lt_one hi
  ipra_rw [hj0, hi0] using [subst_entry, subst_unit]
  exact (unit_one_entry_zero hp).eqTrans (scalar_entry_eq_self hp hp).eqSymm

private theorem mul_one_scalar_eq {p N v : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    Γ ⊢[PRAAx] mul p N one one v one ≐ v :=
  (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N one one (.eqRefl v) (unit_one_eq_one hp).eqSymm).eqTrans (mul_unit hp hv)

private theorem add_one_scalar_eq {p s : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] lt (succ s) p) :
    Γ ⊢[PRAAx] add p one one s one ≐ succ s := by
  have h1 := le_trans Common.one_le_two hp
  have hslt : Γ ⊢[PRAAx] lt (succ s) (size p one one) :=
    lt_congr (.eqRefl (succ s)) (size_one_one_eq_p p).eqSymm hs
  refine ext h1 (add_lt one one s one h1) hslt ?_
  unfold agree sameColumn
  ipra_enter [hj, hi] with [hp, h1, hs] using [subst_entry, subst_add]
  have hj0 := eq_zero_of_lt_one hj
  have hi0 := eq_zero_of_lt_one hi
  ipra_rw [hj0, hi0] using [subst_entry, subst_add]
  have hs_lt : _ ⊢[PRAAx] lt _ _ := lt_of_le_of_lt (le_succ_self _) hs
  refine (add_at _ one h1 one_lt_one one_lt_one).eqTrans ?_
  refine (congrAp2 remF
    ((congrAdd (scalar_entry_eq_self hp hs_lt) (scalar_entry_eq_self hp hp)).eqTrans
      (succ_eq_add_one _).eqSymm) (.eqRefl _)).eqTrans ?_
  exact (rem_of_lt (Common.pos_of_two_le hp) hs).eqTrans (scalar_entry_eq_self hp hs).eqSymm

private theorem rem_split_succ (m d M : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rem M (pw m (succ d)) ≐
      Foundations.RuntimeWordAppend.append m d (rem M (pw m d)) (digit m M d) := by
  have hP := Common.pos_of_one_le (pw_one_le hm d)
  have hm_pos := Common.pos_of_one_le hm
  have hP1 := Common.pos_of_one_le (pw_one_le hm (succ d))
  unfold Foundations.RuntimeWordAppend.append digit
  have hM1 : Γ ⊢[PRAAx] M ≐ rem M (pw m d) + pw m d * quo M (pw m d) :=
    (div_mod_at (x := M) hP).andE₁.eqTrans (by ipra_ring)
  have hQ : Γ ⊢[PRAAx] quo M (pw m d) ≐ rem (quo M (pw m d)) m + m * quo (quo M (pw m d)) m :=
    (div_mod_at (x := quo M (pw m d)) hm_pos).andE₁.eqTrans (by ipra_ring)
  have ps : Γ ⊢[PRAAx] pw m (succ d) ≐ pw m d * m := pw_succ m d
  have hsplit : Γ ⊢[PRAAx] M ≐
      (rem M (pw m d) + rem (quo M (pw m d)) m * pw m d) +
        pw m (succ d) * quo (quo M (pw m d)) m :=
    hM1.eqTrans ((congrAdd (.eqRefl _) (congrMul (.eqRefl _) hQ)).eqTrans
      (by ipra_rw [ps]; ipra_ring))
  have hlt : Γ ⊢[PRAAx] lt (rem M (pw m d) + rem (quo M (pw m d)) m * pw m d) (pw m (succ d)) :=
    lt_congr (.eqRefl _) ps.eqSymm
      (Foundations.MixedRadixExpansion.append_interval
        (div_mod_at (x := M) hP).andE₂ (div_mod_at (x := quo M (pw m d)) hm_pos).andE₂)
  have hrem_add := Division.div_mod_add_mul
    (x := rem M (pw m d) + rem (quo M (pw m d)) m * pw m d)
    (k := quo (quo M (pw m d)) m) hP1
  exact (congrAp2 remF hsplit (.eqRefl _)).eqTrans
    (hrem_add.andE₂.eqTrans (rem_of_lt hP1 hlt))

private theorem horizontal_rem_succ (p N d M : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem M (size p N (succ d)) ≐
      horizontal p N d (rem M (size p N d)) (digit (pw p N) M d) :=
  rem_split_succ (pw p N) d M (pw_one_le hp N)

/-! ## Core definitions: column extraction, frame spans, and subspaces -/

/-- The `j`-th column of an `N × k` packed matrix over `𝔽_p`, as a vector `< pw p N`. -/
def colVec (p N M j : PTm n) : PTm n := digit (pw p N) M j

ipra_subst colVec [subst_digit]

theorem colVec_lt (p N M j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (colVec p N M j) (size p N one) :=
  lt_size_one_of_lt_pw (div_mod_at (Common.pos_of_one_le (pw_one_le hp N))).andE₂

theorem colVec_horizontal_left (V j : PTm n) {p N k M : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] colVec p N (horizontal p N k M V) j ≐ colVec p N M j :=
  digit_before (pw p N) k M V j (pw_one_le hp N) hj

theorem colVec_horizontal_new {p N k M V : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (hv : Γ ⊢[PRAAx] lt V (size p N one)) :
    Γ ⊢[PRAAx] colVec p N (horizontal p N k M V) k ≐ V :=
  digit_new (pw p N) k M V (pw_one_le hp N) hm (lt_pw_of_lt_size_one hv)

theorem colVec_horizontal_right (V j : PTm n) {p N k M : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hm : Γ ⊢[PRAAx] lt M (size p N k)) :
    Γ ⊢[PRAAx] colVec p N (horizontal p N k M V) (k + j) ≐ colVec p N V j := by
  have h1 := (digit_quotient (horizontal p N k M V) k j (pw_one_le hp N)).eqSymm
  have h2 := append_quotient (pw p N) k M V (pw_one_le hp N) hm
  exact h1.eqTrans (by unfold colVec; ipra_rw [h2] using [subst_digit])

theorem colVec_one_zero {p N v : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    Γ ⊢[PRAAx] colVec p N v zero ≐ v := by
  unfold colVec digit
  exact (congrAp2 remF
    ((congrAp2 quoF (.eqRefl v) (pw_zero (pw p N))).eqTrans (quo_one_eq v))
    (.eqRefl (pw p N))).eqTrans
    (rem_of_lt (Common.pos_of_one_le (pw_one_le hp N)) (lt_pw_of_lt_size_one hv))

private theorem colVec_congr_idx {p N M j₁ j₂ : PTm n} (h : Γ ⊢[PRAAx] j₁ ≐ j₂) :
    Γ ⊢[PRAAx] colVec p N M j₁ ≐ colVec p N M j₂ := by
  ipra_rw [h] using [subst_colVec]

private theorem colVec_congr_mat {p N M₁ M₂ j : PTm n} (h : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] colVec p N M₁ j ≐ colVec p N M₂ j := by
  ipra_rw [h] using [subst_colVec]

/-- Predicate asserting that `v < size p N one` lies in the column span of a split frame `M`. -/
def inFrameSpan (p N k M v : PTm n) : Fm PTm n :=
  lt v (size p N one) ⋏ mul p N N one (frameResidual p N k M) v ≐ zero

ipra_subst inFrameSpan [subst_size, subst_mul, subst_frameResidual]

private theorem elim_disjoint {p N d₁ M₁ d₂ M₂ v : PTm n}
    (hdisj : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d₁) (Syn.shift M₁) (var 0) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d₂) (Syn.shift M₂) (var 0) ⟶
      var 0 ≐ zero))
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (h1 : Γ ⊢[PRAAx] inFrameSpan p N d₁ M₁ v)
    (h2 : Γ ⊢[PRAAx] inFrameSpan p N d₂ M₂ v) :
    Γ ⊢[PRAAx] v ≐ zero := by
  have hq := Prf.allE v hdisj
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inFrameSpan,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at hq
  exact ((hq.impE hv).impE h1).impE h2

/-- Predicate asserting that `W(·, z)` defines an additive subgroup (hence `𝔽_p`-subspace)
of `𝔽_p^N`. Membership of `v < size p N one` is `neg (inst2 W v z ≐ zero)`. -/
def isSubspace (W : PTm 2) (p N z : PTm n) : Fm PTm n :=
  neg (inst2 W zero z ≐ zero) ⋏
  Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
    neg (inst2 W (var 0) (Syn.shift z) ≐ zero) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift (size p N one))) ⟶
      neg (inst2 W (var 0) (Syn.shift (Syn.shift z)) ≐ zero) ⟶
      neg (inst2 W (add (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N)) one
        (var 1) (var 0)) (Syn.shift (Syn.shift z)) ≐ zero)))

@[simp] theorem subst_isSubspace {r : ℕ} (σ : Fin n → PTm r) (W : PTm 2) (p N z : PTm n) :
    (isSubspace W p N z).subst σ =
      isSubspace W (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ z) := by
  simp only [isSubspace, Fm.subst_and, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot,
    subst_lt, subst_inst2, subst_size, subst_add, subst_one_local, Syn.subst_var,
    Syn.subst_up_shift, ConciseIPRA.PTm.subst_zero]
  rfl

theorem isSubspace_zero {W : PTm 2} {p N z : PTm n}
    (hW : Γ ⊢[PRAAx] isSubspace W p N z) :
    Γ ⊢[PRAAx] neg (inst2 W zero z ≐ zero) :=
  hW.andE₁

theorem isSubspace_add {W : PTm 2} {p N z u v : PTm n}
    (hW : Γ ⊢[PRAAx] isSubspace W p N z)
    (hu : Γ ⊢[PRAAx] lt u (size p N one)) (hWu : Γ ⊢[PRAAx] neg (inst2 W u z ≐ zero))
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) (hWv : Γ ⊢[PRAAx] neg (inst2 W v z ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 W (add p N one u v) z ≐ zero) := by
  have h1 := Prf.allE u hW.andE₂
  simp only [neg, Fm.subst_imp, Fm.subst_all, Fm.subst_eq, Fm.subst_bot, subst_lt, subst_inst2,
    subst_add, subst_one_local, Syn.subst_inst_shift,
    Syn.subst_up_shift, ConciseIPRA.PTm.subst_zero] at h1
  have h2 := Prf.allE v ((h1.impE hu).impE hWu)
  simp only [neg, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot, subst_lt, subst_inst2, subst_size,
    subst_add, subst_one_local, Syn.subst_var, Syn.inst_zero, Syn.inst_succ,
    Syn.subst_inst_shift, Syn.subst_id, ConciseIPRA.PTm.subst_zero,
    subst_inst_up_one, subst_inst_up_zero] at h2
  exact (h2.impE hv).impE hWv

/-- Object-level formula stating that `W(·, z)` equals the column span of `B`. -/
def spansSubspace (W : PTm 2) (p N d B z : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
    ((neg (inst2 W (var 0) (Syn.shift z) ≐ zero) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift B) (var 0)) ⋏
     (inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift B) (var 0) ⟶
      neg (inst2 W (var 0) (Syn.shift z) ≐ zero))))

@[simp] theorem subst_spansSubspace {r : ℕ} (σ : Fin n → PTm r) (W : PTm 2) (p N d B z : PTm n) :
    (spansSubspace W p N d B z).subst σ =
      spansSubspace W (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ d)
        (Syn.subst σ B) (Syn.subst σ z) := by
  simp only [spansSubspace, Fm.subst_all, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, neg,
    Fm.subst_bot, subst_lt, subst_size, subst_inst2, subst_inFrameSpan, subst_one_local,
    Syn.subst_var, Syn.subst_up_shift, ConciseIPRA.PTm.subst_zero]
  rfl

theorem spansSubspace_iff {W : PTm 2} {p N d B z v : PTm n}
    (h : Γ ⊢[PRAAx] spansSubspace W p N d B z)
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    (Γ ⊢[PRAAx] neg (inst2 W v z ≐ zero)) ↔ (Γ ⊢[PRAAx] inFrameSpan p N d B v) := by
  have ha := Prf.allE v h
  simp only [Fm.subst_imp, Fm.subst_and, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_size,
    subst_inst2, subst_inFrameSpan, subst_one_local, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at ha
  have hp := ha.impE hv
  exact ⟨fun hw => hp.andE₁.impE hw, fun hs => hp.andE₂.impE hs⟩

/-- Object-level inclusion `W₁(·, z₁) ⊆ W₂(·, z₂)` inside `𝔽_p^N`. -/
def subOf (W₁ W₂ : PTm 2) (p N z₁ z₂ : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
    neg (inst2 W₁ (var 0) (Syn.shift z₁) ≐ zero) ⟶
    neg (inst2 W₂ (var 0) (Syn.shift z₂) ≐ zero))

@[simp] theorem subst_subOf {r : ℕ} (σ : Fin n → PTm r) (W₁ W₂ : PTm 2) (p N z₁ z₂ : PTm n) :
    (subOf W₁ W₂ p N z₁ z₂).subst σ =
      subOf W₁ W₂ (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ z₁) (Syn.subst σ z₂) := by
  simp only [subOf, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot,
    subst_lt, subst_size, subst_inst2, subst_one_local, Syn.subst_var, Syn.subst_up_shift,
    ConciseIPRA.PTm.subst_zero]
  rfl

theorem subOf_at {W₁ W₂ : PTm 2} {p N z₁ z₂ v : PTm n}
    (h : Γ ⊢[PRAAx] subOf W₁ W₂ p N z₁ z₂)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hw : Γ ⊢[PRAAx] neg (inst2 W₁ v z₁ ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 W₂ v z₂ ≐ zero) := by
  have ha := Prf.allE v h
  simp only [Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot, subst_lt,
    subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_zero] at ha
  exact (ha.impE hv).impE hw

/-- Every column `j < k` of `M` lies in the subspace `W(·, z)`. -/
def colsInSubspace (W : PTm 2) (p N k M z : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    neg (inst2 W (colVec (Syn.shift p) (Syn.shift N) (Syn.shift M) (var 0)) (Syn.shift z) ≐ zero))

@[simp] theorem subst_colsInSubspace {r : ℕ} (σ : Fin n → PTm r) (W : PTm 2) (p N k M z : PTm n) :
    (colsInSubspace W p N k M z).subst σ =
      colsInSubspace W (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ k)
        (Syn.subst σ M) (Syn.subst σ z) := by
  simp only [colsInSubspace, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot,
    subst_lt, subst_inst2, subst_colVec, Syn.subst_var, Syn.subst_up_shift,
    ConciseIPRA.PTm.subst_zero]
  rfl

theorem colsInSubspace_at {W : PTm 2} {p N k M z j : PTm n}
    (h : Γ ⊢[PRAAx] colsInSubspace W p N k M z) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] neg (inst2 W (colVec p N M j) z ≐ zero) := by
  have ha := Prf.allE j h
  simp only [Fm.subst_imp, Fm.subst_eq, neg, Fm.subst_bot, subst_lt, subst_inst2, subst_colVec,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at ha
  exact ha.impE hj

theorem colsInSubspace_zero (W : PTm 2) (p N M z : PTm n) :
    Γ ⊢[PRAAx] colsInSubspace W p N zero M z := by
  unfold colsInSubspace
  ipra_enter [hj]
  exact lt_zero_absurd _ hj

theorem colsInSubspace_horizontal {W : PTm 2} {p N k M V z : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (hv : Γ ⊢[PRAAx] lt V (size p N one))
    (hM : Γ ⊢[PRAAx] colsInSubspace W p N k M z)
    (hV : Γ ⊢[PRAAx] neg (inst2 W V z ≐ zero)) :
    Γ ⊢[PRAAx] colsInSubspace W p N (succ k) (horizontal p N k M V) z := by
  unfold colsInSubspace
  ipra_enter [hj] with [hp, hm, hv, hM, hV] using [subst_inst2, subst_colVec, subst_horizontal]
  ipra_cases (lt_succ_cases hj) as [hlt_k, heq_k] with [hp, hm, hv, hM, hV]
  · have hc := colVec_horizontal_left (p := Syn.shift p) (N := Syn.shift N) (k := Syn.shift k)
      (M := Syn.shift M) (Syn.shift V) (var 0) hp hlt_k
    have hm' := colsInSubspace_at hM hlt_k
    exact .impI (hm'.wk.impE ((congrInst2 W hc.wk.eqSymm (.eqRefl _)).eqTrans .hyp0))
  · have hc := (colVec_congr_idx heq_k).eqTrans (colVec_horizontal_new hp hm hv)
    exact .impI (hV.wk.impE ((congrInst2 W hc.wk.eqSymm (.eqRefl _)).eqTrans .hyp0))

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem size_congr_k {p N k₁ k₂ : PTm n} (h : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] size p N k₁ ≐ size p N k₂ := by
  ipra_rw [h] using [subst_size]

private def colBit (W : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let N := fstT (sndT a)
  let M := fstT (sndT (sndT a))
  let z := sndT (sndT (sndT a))
  inst2 W (colVec p N M (var 0)) z

private def colBitData (p N M z : PTm n) : PTm n :=
  pairT (pairT p (pairT N (pairT M z))) zero

ipra_subst colBitData

private theorem colBit_at (W : PTm 2) (p N M z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (colBit W) j (colBitData p N M z) ≐ inst2 W (colVec p N M j) z := by
  change Γ ⊢[PRAAx] Syn.subst ![j, colBitData p N M z] (colBit W) ≐ _
  simp only [colBit, colBitData, subst_inst2, subst_colVec, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let a := fstT (pairT (pairT p (pairT N (pairT M z))) zero)
  have ha : Γ ⊢[PRAAx] a ≐ pairT p (pairT N (pairT M z)) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT a ≐ p := (fst_congr ha).eqTrans (fst_pair _ _)
  have h1 : Γ ⊢[PRAAx] sndT a ≐ pairT N (pairT M z) := (snd_congr ha).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT a) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT a) ≐ pairT M z := (snd_congr h1).eqTrans (snd_pair _ _)
  have hM : Γ ⊢[PRAAx] fstT (sndT (sndT a)) ≐ M := (fst_congr h2).eqTrans (fst_pair _ _)
  have hz : Γ ⊢[PRAAx] sndT (sndT (sndT a)) ≐ z := (snd_congr h2).eqTrans (snd_pair _ _)
  refine congrInst2 W ?_ hz
  ipra_rw [hp, hN, hM] using [subst_colVec]

private theorem colsInSubspace_iff_allB (W : PTm 2) (p N k M z : PTm n) :
    (Γ ⊢[PRAAx] colsInSubspace W p N k M z) ↔
    (Γ ⊢[PRAAx] allB (colBit W) k (colBitData p N M z) ≐ one) := by
  constructor
  · intro h
    refine all_intro (colBit W) ?_
    ipra_enter [hj] with [h] using [subst_colBitData]
    have hm := colsInSubspace_at h hj
    exact .impI (hm.wk.impE ((colBit_at W _ _ _ _ _).wk.eqSymm.eqTrans .hyp0))
  · intro h
    unfold colsInSubspace
    ipra_enter [hj] with [h] using [subst_inst2, subst_colVec]
    have hb := all_elim (colBit W) h hj
    exact .impI (hb.wk.impE ((colBit_at W _ _ _ _ _).wk.eqTrans .hyp0))

-- ============================================================================
-- Section 1: Pivot functionals, Steinitz extension & kernel injectivity
-- ============================================================================

private def pivotTest : PTm 2 :=
  let a := fstT (var 1)
  eqb (entry (fstT a) (sndT a) (sndT (var 1)) (var 0) zero) zero

/-- Least row index `i < N` where column vector `v` has a nonzero entry mod `p`. -/
def pivotRow (p N v : PTm n) : PTm n :=
  mu pivotTest N (pairT (pairT p N) v)

ipra_subst pivotRow [mu, subst_ap2]

private theorem pivotTest_at (p N v i : PTm n) :
    Γ ⊢[PRAAx] inst2 pivotTest i (pairT (pairT p N) v) ≐ eqb (entry p N v i zero) zero := by
  ipra_eval [pivotTest, subst_eqb, subst_entry]

/-- Every nonzero column vector `v < size p N one` has a pivot row `i₀ < N` with `1 ≤ v_{i₀} < p`. -/
theorem pivotRow_spec {p N v : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hnz : Γ ⊢[PRAAx] neg (v ≐ zero)) :
    Γ ⊢[PRAAx] lt (pivotRow p N v) N ⋏
      le one (entry p N v (pivotRow p N v) zero) ⋏
      lt (entry p N v (pivotRow p N v) zero) p := by
  have sp := search_spec (Γ := Γ) (f := pivotTest) N zero (pairT (pairT p N) v)
  refine .orE (lt_or_eq_of_le sp.andE₁) ?_ ?_
  · have hlt : (lt (pivotRow p N v) N) :: Γ ⊢[PRAAx] lt (pivotRow p N v) N := Prf.hyp0
    have hbit : (lt (pivotRow p N v) N) :: Γ ⊢[PRAAx] eqb (entry p N v (pivotRow p N v) zero) zero ≐ zero :=
      (pivotTest_at p N v (pivotRow p N v)).eqSymm.eqTrans (sp.wk.andE₂.andE₁.impE hlt)
    have he_ne : (lt (pivotRow p N v) N) :: Γ ⊢[PRAAx] neg (entry p N v (pivotRow p N v) zero ≐ zero) :=
      .impI (one_ne_zero _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans hbit.wk))
    exact .andI hlt (.andI (OrderTactics.one_le_of_ne_zero he_ne)
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.entry_lt N v (pivotRow p N v) zero hp.wk))
  · have heq : (pivotRow p N v ≐ N) :: Γ ⊢[PRAAx] pivotRow p N v ≐ N := Prf.hyp0
    have hv0 : (pivotRow p N v ≐ N) :: Γ ⊢[PRAAx] v ≐ zero := by
      refine ext hp.wk hv.wk (zero_lt N one hp.wk) ?_
      unfold agree sameColumn
      have hp' := hp.wk (ψ := pivotRow p N v ≐ N)
      ipra_enter [hj, hi] with [hp', heq] using [subst_entry, subst_pivotRow]
      have hj0 := eq_zero_of_lt_one hj
      ipra_rw [hj0] using [subst_entry]
      have hmin := search_minimal (f := pivotTest) (lt_congr (.eqRefl _) heq.eqSymm hi)
      have hne0 : _ ⊢[PRAAx] neg (eqb (entry _ _ _ _ zero) zero ≐ zero) :=
        .impI (hmin.wk.impE ((pivotTest_at _ _ _ _).wk.eqTrans .hyp0))
      have he0 : _ ⊢[PRAAx] entry _ _ _ _ zero ≐ zero :=
        .orE (eqb_cases _ zero) (.botE _ (hne0.wk.impE Prf.hyp0)) (eq_of_eqb Prf.hyp0)
      exact he0.eqTrans (entry_zero_col.eqTrans (coef_zero_word hp' _)).eqSymm
    exact .botE _ (hnz.wk.impE hv0)

/-- A `1 × N` row matrix with scalar `u` in column `i₀` and `0` elsewhere. -/
def coordRow (p N i₀ u : PTm n) : PTm n :=
  pack (eqb (var 0) (fstT (var 2)) * sndT (var 2)) p one N (pairT i₀ u)

ipra_subst coordRow [subst_pack]

theorem coordRow_lt (p N i₀ u : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (coordRow p N i₀ u) (size p one N) :=
  LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.pack_lt _ one N _ hp

private theorem coordRow_at {p N i₀ u j : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry p one (coordRow p N i₀ u) zero j ≐ rem (eqb j i₀ * u) p := by
  refine (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.pack_at _ _ hp one_lt_one hj).eqTrans ?_
  exact congrAp2 remF (by ipra_eval [subst_eqb]) (.eqRefl p)

/-- Dual `1 × N` row functional sending nonzero `v` to `1` modulo `p`. -/
def dualRow (p N v : PTm n) : PTm n :=
  coordRow p N (pivotRow p N v) (primePowerInverse p one (entry p N v (pivotRow p N v) zero))

ipra_subst dualRow [subst_coordRow, subst_pivotRow, subst_primePowerInverse, subst_entry]

/-- `dualRow p N v` is a `1 × N` matrix over `𝔽_p` satisfying `(dualRow p N v) * v = I_1`. -/
theorem dualRow_mul_eq_unit {p N v : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hnz : Γ ⊢[PRAAx] neg (v ≐ zero)) :
    Γ ⊢[PRAAx] lt (dualRow p N v) (size p one N) ⋏
      mul p one N one (dualRow p N v) v ≐ unit p one := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  refine .andI (coordRow_lt _ _ _ _ h1) ?_
  have piv := pivotRow_spec h1 hv hnz
  let i₀ := pivotRow p N v
  let a := entry p N v i₀ zero
  let inv := primePowerInverse p one a
  have hinv_lt : Γ ⊢[PRAAx] lt inv p :=
    lt_congr (.eqRefl inv) (Common.pw_one p) (prime_power_inverse_lt p one a hp (le_refl one))
  have ha_nz : Γ ⊢[PRAAx] neg (rem a p ≐ zero) := by
    have hrm := rem_of_lt (Common.pos_of_two_le hp.andE₁) piv.andE₂.andE₂
    exact .impI (one_ne_zero _
      (le_antisymm (le_congr (.eqRefl one) (hrm.wk.eqSymm.eqTrans Prf.hyp0) piv.andE₂.andE₁.wk) (zero_le one)))
  have hinv_eq : Γ ⊢[PRAAx] rem (inv * a) p ≐ one :=
    (congrAp2 remF (.eqRefl _) (Common.pw_one p)).eqSymm.eqTrans
      (prime_power_inverse p one a hp (le_refl one) ha_nz)
  have hsum : Γ ⊢[PRAAx] dot p one N (dualRow p N v) v zero zero ≐ inv * a := by
    unfold dot
    refine (sum_supported_at _ piv.andE₁ ?_).eqTrans ?_
    · ipra_enter [hj', hne] with [h1] using [subst_args, subst_dualRow, subst_coordRow]
      refine (factor_at _ _ _ _ _ _ _ _).eqTrans (mul_eq_zero_of_left ?_)
      refine (coordRow_at h1 hj').eqTrans ?_
      have hne' : _ ⊢[PRAAx] neg (var 0 ≐ _) := .impI (hne.wk.impE Prf.hyp0.eqSymm)
      exact (congrAp2 remF ((congrMul (eqb_of_ne hne') (.eqRefl _)).eqTrans (zero_mul _))
        (.eqRefl _)).eqTrans (rem_zero_left h1)
    · have hci := (coordRow_at h1 piv.andE₁).eqTrans
        ((congrAp2 remF ((congrMul (eqb_of_eq (.eqRefl i₀)) (.eqRefl inv)).eqTrans (one_mul inv))
          (.eqRefl p)).eqTrans (rem_of_lt (Common.pos_of_two_le hp.andE₁) hinv_lt))
      exact (factor_at _ _ _ _ _ _ _ _).eqTrans (congrMul hci (.eqRefl a))
  have hL : Γ ⊢[PRAAx] entry p one (mul p one N one (dualRow p N v) v) zero zero ≐ one :=
    (mul_at N (dualRow p N v) v h1 one_lt_one one_lt_one).eqTrans
      ((congrAp2 remF hsum (.eqRefl p)).eqTrans hinv_eq)
  have hEq : Γ ⊢[PRAAx] entry p one (mul p one N one (dualRow p N v) v) zero zero ≐
      entry p one (unit p one) zero zero :=
    hL.eqTrans (unit_one_entry_zero hp.andE₁).eqSymm
  refine ext h1 (mul_lt one N one _ _ h1) (unit_lt one h1) ?_
  unfold agree sameColumn
  ipra_enter [hj, hi] with [hEq] using [subst_entry, subst_mul, subst_dualRow, subst_unit]
  have hj0 := eq_zero_of_lt_one hj
  have hi0 := eq_zero_of_lt_one hi
  ipra_rw [hj0, hi0] using [subst_entry, subst_mul, subst_dualRow, subst_unit]
  exact hEq

/-- Steinitz 1-step frame extension: appending any vector `v` outside the span of a split frame `M`
yields a split frame `[M | v]` of width `k + 1`. -/
theorem steinitz_extend {p N k M v : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (hf : Γ ⊢[PRAAx] frameTest p N k M ≐ one)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hout : Γ ⊢[PRAAx] neg (mul p N N one (frameResidual p N k M) v ≐ zero)) :
    Γ ⊢[PRAAx] frameTest p N (succ k) (horizontal p N k M v) ≐ one := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  let Res := frameResidual p N k M
  let w := mul p N N one Res v
  let R := mul p one N N (dualRow p N w) Res
  have hw_lt : Γ ⊢[PRAAx] lt w (size p N one) := mul_lt N N one Res v h1
  have hdual := (dualRow_mul_eq_unit hp hw_lt hout).andE₂
  have hl := (frameInverse_spec hf).andE₂
  have hRM : Γ ⊢[PRAAx] mul p one N k R M ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc one N N k (dualRow p N w) Res M h1).eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p one N k (.eqRefl _) (residual_kills hp.andE₁ hm hl)).eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero one N k (dualRow p N w) h1))
  have hRv : Γ ⊢[PRAAx] mul p one N one R v ≐ unit p one :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc one N N one (dualRow p N w) Res v h1).eqTrans hdual
  exact horizontal_frame hp.andE₁ (succ_eq_add_one k) hm hv hf hRv hRM

/-- The empty `N × 0` frame is always valid over any modulus `p ≥ 1`. -/
theorem frameTest_zero (p N : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] frameTest p N zero zero ≐ one := by
  have hz_lt : Γ ⊢[PRAAx] lt zero (size p zero N) := zero_lt zero N hp
  have hu0 : Γ ⊢[PRAAx] unit p zero ≐ zero :=
    eq_zero_of_lt_one (lt_congr (.eqRefl _) (size_zero_rows_eq_one p zero) (unit_lt zero hp))
  have hm0 : Γ ⊢[PRAAx] mul p zero N zero zero zero ≐ unit p zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero zero N zero zero hp).eqTrans hu0.eqSymm
  exact frameTest_of hz_lt hm0

/-- Over a prime field `𝔽_p`, any `N × k` matrix with trivial right kernel is a split frame. -/
theorem frame_of_trivial_kernel {p N k M : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (hker : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p k one)) ⟶
      mul (Syn.shift p) (Syn.shift N) (Syn.shift k) one (Syn.shift M) (var 0) ≐ zero ⟶
      var 0 ≐ zero)) :
    Γ ⊢[PRAAx] frameTest p N k M ≐ one := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hres : Γ ⊢[PRAAx] frameTest p N k (rem M (size p N k)) ≐ one := by
    ipra_induct_upto k using [subst_frameTest, subst_size]
    · have hr0 : Γ ⊢[PRAAx] rem M (size p N zero) ≐ zero :=
        eq_zero_of_lt_one (lt_congr (.eqRefl _) (size_zero_eq_one p N)
          (div_mod_at (x := M) (Common.pos_of_one_le (zero_lt N zero h1))).andE₂)
      exact (frameTest_congr_mat hr0).eqTrans (frameTest_zero p N h1)
    · ipra_step [ih, hj] with [hp, h1, hm, hker] using [subst_frameTest, subst_size]
      let p' := Syn.shift p
      let N' := Syn.shift N
      let k' := Syn.shift k
      let M0 := Syn.shift M
      let j : PTm (n + 1) := var 0
      let M' := rem M0 (size p' N' j)
      let v := colVec p' N' M0 j
      have hm' : _ ⊢[PRAAx] lt M' (size p' N' j) :=
        (div_mod_at (x := M0) (Common.pos_of_one_le (zero_lt N' j h1))).andE₂
      have hv : _ ⊢[PRAAx] lt v (size p' N' one) := colVec_lt p' N' M0 j h1
      have hsucc : _ ⊢[PRAAx] rem M0 (size p' N' (succ j)) ≐ horizontal p' N' j M' v :=
        horizontal_rem_succ p' N' j M0 h1
      refine (frameTest_congr_mat hsucc).eqTrans ?_
      refine steinitz_extend hp hm' ih hv (.impI ?_)
      let ψ := mul p' N' N' one (frameResidual p' N' j M') v ≐ zero
      have h1' := h1.wk (ψ := ψ)
      have hp' := hp.wk (ψ := ψ)
      have hm'' := hm.wk (ψ := ψ)
      have hm''' := hm'.wk (ψ := ψ)
      have hv' := hv.wk (ψ := ψ)
      have hj' := hj.wk (ψ := ψ)
      have hsucc' := hsucc.wk (ψ := ψ)
      have hker' := hker.wk (ψ := ψ)
      let c' := mul p' j N' one (frameInverse p' N' j M') v
      let negOne := minus p' (one * one) (unit p' one)
      let w0 := vertical p' j one one c' negOne
      let w := vertical p' (succ j) (monus k' (succ j)) one w0 zero
      have hc'_lt : _ ⊢[PRAAx] lt c' (size p' j one) := mul_lt j N' one _ v h1'
      have hM'c' : _ ⊢[PRAAx] mul p' N' j one M' c' ≐ v :=
        residual_factor hp'.andE₁ hv' Prf.hyp0
      have hw0_lt : _ ⊢[PRAAx] lt w0 (size p' (succ j) one) :=
        vertical_lt one c' negOne h1' (succ_eq_add_one j)
      have hw_lt : _ ⊢[PRAAx] lt w (size p' k' one) :=
        vertical_lt one w0 zero h1' (eq_add_of_le hj')
      have hMsw0 : _ ⊢[PRAAx] mul p' N' (succ j) one (horizontal p' N' j M' v) w0 ≐ zero :=
        (mul_horizontal_vertical one v c' negOne h1' (succ_eq_add_one j) hm''').eqTrans
          ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p' N' one hM'c'
            (mul_neg_one_eq_minus hp'.andE₁ hv')).eqTrans (padd_neg_mat h1'))
      have hsp := eq_add_of_le hj'
      have hpM := horizontal_parts h1' hsp hm''
      have hMw := (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' k' one hpM.andE₂.andE₂.eqSymm (.eqRefl w)).eqTrans
        ((mul_horizontal_vertical one (quo M0 (size p' N' (succ j))) w0 zero h1' hsp hpM.andE₁).eqTrans
          ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p' N' one
            ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' (succ j) one hsucc' (.eqRefl w0)).eqTrans hMsw0)
            (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N' (monus k' (succ j)) one _ h1')).eqTrans
            (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1' (zero_lt N' one h1'))))
      have hka := Prf.allE w hker'
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_mul, subst_one_local,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_inst_up_shift, ConciseIPRA.PTm.subst_zero] at hka
      have hw_zero := (hka.impE hw_lt).impE hMw
      have hw0_zero :=
        (vertical_components h1' hw0_lt (zero_lt (monus k' (succ j)) one h1')
          (zero_lt (succ j) one h1') (zero_lt (monus k' (succ j)) one h1')
          (hw_zero.eqTrans (vertical_zero p' (succ j) (monus k' (succ j)) one h1' hsp).eqSymm)).andE₁
      have hneg_zero :=
        (vertical_components h1' hc'_lt (minus_lt_size h1')
          (zero_lt j one h1') (zero_lt one one h1')
          (hw0_zero.eqTrans (vertical_zero p' j one one h1' (succ_eq_add_one j)).eqSymm)).andE₂
      exact (neg_one_ne_zero hp'.andE₁).impE hneg_zero
  exact (frameTest_congr_mat (rem_of_lt (Common.pos_of_one_le (zero_lt N k h1)) hm)).eqSymm.eqTrans hres

-- ============================================================================
-- Section 2: Framed column spans, subspace closure & greedy basis/complement
-- ============================================================================

/-- Characterization of `inFrameSpan`: `v` lies in the span of a split frame `M` iff
`v = M * c` for a (unique) coordinate vector `c = frameInverse(M) * v < size p k one`. -/
theorem inFrameSpan_iff_coord {p N k M v : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (hf : Γ ⊢[PRAAx] frameTest p N k M ≐ one)
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    (Γ ⊢[PRAAx] inFrameSpan p N k M v) ↔
    (∃ c : PTm n, (Γ ⊢[PRAAx] lt c (size p k one)) ∧
      (Γ ⊢[PRAAx] mul p N k one M c ≐ v)) := by
  have h1 := le_trans Common.one_le_two hp
  constructor
  · intro hin
    exact ⟨mul p k N one (frameInverse p N k M) v, mul_lt k N one _ v h1,
      residual_factor hp hv hin.andE₂⟩
  · rintro ⟨c, _, hmc⟩
    have hm_inv := (frameInverse_spec hf).andE₂
    exact .andI hv
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one (.eqRefl _) hmc.eqSymm).eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N k one (frameResidual p N k M) M c h1).eqSymm.eqTrans
          ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N k one (residual_kills hp hm hm_inv) (.eqRefl c)).eqTrans
            (zero_mul_matrix N k one c h1))))

/-- Every additive subgroup of `𝔽_p^N` is closed under scalar multiplication by `s < p`. -/
theorem subspace_mul_scalar {W : PTm 2} {p N v s z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N z)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hWv : Γ ⊢[PRAAx] neg (inst2 W v z ≐ zero))
    (hs : Γ ⊢[PRAAx] lt s p) :
    Γ ⊢[PRAAx] neg (inst2 W (mul p N one one v s) z ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp
  ipra_induct_upto s using [subst_inst2, subst_mul]
  · have h0 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N one one v h1
    exact .impI ((isSubspace_zero hW).wk.impE ((congrInst2 W h0.wk.eqSymm (.eqRefl z)).eqTrans .hyp0))
  · ipra_step [ih, hlt] with [hp, h1, hW, hv, hWv, hs] using [subst_inst2, subst_mul]
    let p' := Syn.shift p
    let N' := Syn.shift N
    let v' := Syn.shift v
    let z' := Syn.shift z
    let j : PTm (n + 1) := var 0
    have hstep : _ ⊢[PRAAx] mul p' N' one one v' (succ j) ≐
        add p' N' one (mul p' N' one one v' j) v' :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' one one (.eqRefl v') (add_one_scalar_eq hp (lt_of_le_of_lt hlt hs)).eqSymm).eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_add N' one one v' j one h1).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p' N' one (.eqRefl _) (mul_one_scalar_eq hp hv)))
    have hsum := isSubspace_add hW (mul_lt N' one one v' j h1) ih hv hWv
    exact .impI (hsum.wk.impE ((congrInst2 W hstep.wk.eqSymm (.eqRefl z')).eqTrans .hyp0))

/-- Every subspace `W` is closed under negation `minus p (one * N) v`. -/
theorem subspace_neg_mem {W : PTm 2} {p N v z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N z)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hWv : Γ ⊢[PRAAx] neg (inst2 W v z ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 W (minus p (one * N) v) z ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp
  have hs : Γ ⊢[PRAAx] lt (minus p (one * one) (unit p one)) p :=
    lt_congr (.eqRefl _) (size_one_one_eq_p p) (minus_lt_size h1)
  have hm := subspace_mul_scalar hp hW hv hWv hs
  have heq := mul_neg_one_eq_minus hp hv
  exact .impI (hm.wk.impE ((congrInst2 W heq.wk (.eqRefl z)).eqTrans .hyp0))

private theorem digit_rem_size {p m c i : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hlt : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry p m (rem c (size p m one)) i zero ≐ digit p c i := by
  refine entry_zero_col.eqTrans ?_
  ipra_rw [size_one_eq_pw p m] using [subst_digit]
  exact LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix c hp hlt

private theorem entry_one_digit_self {p c j : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] entry p one (digit p c j) zero zero ≐ digit p c j := by
  refine entry_zero_col.eqTrans ?_
  unfold digit
  exact (congrAp2 remF
    ((congrAp2 quoF (.eqRefl _) (pw_zero p)).eqTrans (quo_one_eq _))
    (.eqRefl p)).eqTrans (rem_of_lt (Common.pos_of_one_le hp)
      (div_mod_at (Common.pos_of_one_le hp)).andE₂)

private theorem col_split_succ (p j c : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem c (size p (succ j) one) ≐
      vertical p j one one (rem c (size p j one)) (digit p c j) := by
  have hlt1 : Γ ⊢[PRAAx] lt (rem c (size p (succ j) one)) (size p (succ j) one) :=
    (div_mod_at (x := c) (Common.pos_of_one_le (zero_lt (succ j) one hp))).andE₂
  have hlt2 : Γ ⊢[PRAAx] lt (vertical p j one one (rem c (size p j one)) (digit p c j))
      (size p (succ j) one) :=
    vertical_lt one _ _ hp (succ_eq_add_one j)
  refine ext hp hlt1 hlt2 ?_
  unfold agree sameColumn
  ipra_enter [hj, hi] with [hp] using [subst_entry, subst_vertical, subst_digit]
  have hj0 := eq_zero_of_lt_one hj
  ipra_rw [hj0] using [subst_entry, subst_vertical, subst_digit]
  let p' := Syn.shift (Syn.shift p)
  let j' := Syn.shift (Syn.shift j)
  let c' := Syn.shift (Syn.shift c)
  let i : PTm (n + 2) := var 0
  have hrem_entry := digit_rem_size (c := c') hp hi
  ipra_cases (lt_succ_cases hi) as [hij, hieq] with [hp, hrem_entry]
  · have htop := vertical_top (rem c' (size p' j' one)) (digit p' c' j') hp (succ_eq_add_one j') hij one_lt_one
    have hlow := digit_rem_size (c := c') hp hij
    exact hrem_entry.eqTrans (htop.eqTrans hlow).eqSymm
  · have hbot := vertical_bottom (rem c' (size p' j' one)) (digit p' c' j') hp (succ_eq_add_one j') one_lt_one one_lt_one
    refine hrem_entry.eqTrans ?_
    ipra_rw [hieq] using [subst_digit, subst_entry]
    have hbot' := hbot.eqTrans (entry_one_digit_self hp)
    ipra_rw [add_zero j'] at hbot' using [subst_entry]
    exact hbot'.eqSymm

/-- Every linear combination `M * c` of columns in a subspace `W` lies in `W`. -/
theorem subspace_mul_mem {W : PTm 2} {p N k M c z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N z)
    (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (hcols : Γ ⊢[PRAAx] colsInSubspace W p N k M z)
    (hc : Γ ⊢[PRAAx] lt c (size p k one)) :
    Γ ⊢[PRAAx] neg (inst2 W (mul p N k one M c) z ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp
  have hres : Γ ⊢[PRAAx] neg (inst2 W (mul p N k one (rem M (size p N k)) (rem c (size p k one))) z ≐ zero) := by
    ipra_induct_upto k using [subst_inst2, subst_mul, subst_size]
    · have hc0 : Γ ⊢[PRAAx] rem c (size p zero one) ≐ zero :=
        eq_zero_of_lt_one (lt_congr (.eqRefl _) (size_zero_rows_eq_one p one)
          (div_mod_at (x := c) (Common.pos_of_one_le (zero_lt zero one h1))).andE₂)
      have hz : Γ ⊢[PRAAx] mul p N zero one (rem M (size p N zero)) (rem c (size p zero one)) ≐ zero :=
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N zero one
          (.eqRefl (rem M (size p N zero))) hc0).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N zero one (rem M (size p N zero)) h1)
      exact .impI ((isSubspace_zero hW).wk.impE ((congrInst2 W hz.wk.eqSymm (.eqRefl z)).eqTrans .hyp0))
    · ipra_step [ih, hj] with [hp, h1, hW, hm, hcols, hc] using [subst_inst2, subst_mul, subst_size]
      let p' := Syn.shift p
      let N' := Syn.shift N
      let M0 := Syn.shift M
      let c0 := Syn.shift c
      let z' := Syn.shift z
      let j : PTm (n + 1) := var 0
      let M' := rem M0 (size p' N' j)
      let v := colVec p' N' M0 j
      let c' := rem c0 (size p' j one)
      let s := digit p' c0 j
      have hm' : _ ⊢[PRAAx] lt M' (size p' N' j) :=
        (div_mod_at (x := M0) (Common.pos_of_one_le (zero_lt N' j h1))).andE₂
      have hv : _ ⊢[PRAAx] lt v (size p' N' one) := colVec_lt p' N' M0 j h1
      have hsuccM : _ ⊢[PRAAx] rem M0 (size p' N' (succ j)) ≐ horizontal p' N' j M' v :=
        horizontal_rem_succ p' N' j M0 h1
      have hsuccC : _ ⊢[PRAAx] rem c0 (size p' (succ j) one) ≐ vertical p' j one one c' s :=
        col_split_succ p' j c0 h1
      have hWv : _ ⊢[PRAAx] neg (inst2 W v z' ≐ zero) := colsInSubspace_at hcols hj
      have hs_lt : _ ⊢[PRAAx] lt s p' := (div_mod_at (Common.pos_of_one_le h1)).andE₂
      have hvs := subspace_mul_scalar hp hW hv hWv hs_lt
      have hprod : _ ⊢[PRAAx] mul p' N' (succ j) one (rem M0 (size p' N' (succ j)))
          (rem c0 (size p' (succ j) one)) ≐
          add p' N' one (mul p' N' j one M' c') (mul p' N' one one v s) :=
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' (succ j) one hsuccM hsuccC).eqTrans
          (mul_horizontal_vertical one v c' s h1 (succ_eq_add_one j) hm')
      have hsum := isSubspace_add hW (mul_lt N' j one M' c' h1) ih (mul_lt N' one one v s h1) hvs
      exact .impI (hsum.wk.impE ((congrInst2 W hprod.wk.eqSymm (.eqRefl z')).eqTrans .hyp0))
  have hm_eq := rem_of_lt (Common.pos_of_one_le (zero_lt N k h1)) hm
  have hc_eq := rem_of_lt (Common.pos_of_one_le (zero_lt k one h1)) hc
  have hfin := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N k one hm_eq hc_eq
  exact .impI (hres.wk.impE ((congrInst2 W hfin.wk (.eqRefl z)).eqTrans .hyp0))

/-! ### Constructive greedy frame extension inside a subspace `W` -/

/-- Test body nonzero iff `var 0 < size p N one` belongs to `W` and lies outside `im(M)`. -/
def outsideVecBody (W : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let N := fstT (sndT a)
  let k := fstT (sndT (sndT a))
  let M := fstT (sndT (sndT (sndT a)))
  let z := sndT (sndT (sndT (sndT a)))
  inst2 W (var 0) z * monus one (eqb (mul p N N one (frameResidual p N k M) (var 0)) zero)

private def outsideData (p N k M z : PTm n) : PTm n :=
  pairT (pairT p (pairT N (pairT k (pairT M z)))) zero

ipra_subst outsideData

private theorem outsideVecBody_at (W : PTm 2) (p N k M z v : PTm n) :
    Γ ⊢[PRAAx] inst2 (outsideVecBody W) v (outsideData p N k M z) ≐
      inst2 W v z * monus one (eqb (mul p N N one (frameResidual p N k M) v) zero) := by
  change Γ ⊢[PRAAx] Syn.subst ![v, outsideData p N k M z] (outsideVecBody W) ≐ _
  simp only [outsideVecBody, outsideData, subst_inst2, PTm.subst_mul, PTm.subst_monus, subst_eqb,
    subst_mul, subst_frameResidual, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  let a := fstT (pairT (pairT p (pairT N (pairT k (pairT M z)))) zero)
  have ha : Γ ⊢[PRAAx] a ≐ pairT p (pairT N (pairT k (pairT M z))) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT a ≐ p := (fst_congr ha).eqTrans (fst_pair _ _)
  have h1 : Γ ⊢[PRAAx] sndT a ≐ pairT N (pairT k (pairT M z)) := (snd_congr ha).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT a) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT a) ≐ pairT k (pairT M z) := (snd_congr h1).eqTrans (snd_pair _ _)
  have hk : Γ ⊢[PRAAx] fstT (sndT (sndT a)) ≐ k := (fst_congr h2).eqTrans (fst_pair _ _)
  have h3 : Γ ⊢[PRAAx] sndT (sndT (sndT a)) ≐ pairT M z := (snd_congr h2).eqTrans (snd_pair _ _)
  have hM : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT a))) ≐ M := (fst_congr h3).eqTrans (fst_pair _ _)
  have hz : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT a))) ≐ z := (snd_congr h3).eqTrans (snd_pair _ _)
  refine congrMul (congrInst2 W (.eqRefl v) hz) ?_
  ipra_rw [hp, hN, hk, hM] using [subst_eqb, subst_mul, subst_frameResidual]

private theorem outsideVecBody_ne_zero_iff (W : PTm 2) (p N k M z v : PTm n) :
    (Γ ⊢[PRAAx] neg (inst2 (outsideVecBody W) v (outsideData p N k M z) ≐ zero)) ↔
    (Γ ⊢[PRAAx] neg (inst2 W v z ≐ zero) ⋏
      neg (mul p N N one (frameResidual p N k M) v ≐ zero)) := by
  have hat := outsideVecBody_at (Γ := Γ) W p N k M z v
  constructor
  · intro h
    have hf := Order.factors_ne_zero (.impI (h.wk.impE (hat.wk.eqTrans .hyp0)))
    refine .andI hf.andE₁ (.impI ?_)
    have heq : (mul p N N one (frameResidual p N k M) v ≐ zero) :: Γ ⊢[PRAAx]
        eqb (mul p N N one (frameResidual p N k M) v) zero ≐ one := eqb_of_eq Prf.hyp0
    have hz : _ ⊢[PRAAx] monus one (eqb (mul p N N one (frameResidual p N k M) v) zero) ≐ zero :=
      (congrMonus (.eqRefl one) heq).eqTrans (le_refl one)
    exact hf.andE₂.wk.impE hz
  · intro h
    have hc : Γ ⊢[PRAAx] monus one (eqb (mul p N N one (frameResidual p N k M) v) zero) ≐ one :=
      (congrMonus (.eqRefl one) (eqb_of_ne h.andE₂)).eqTrans (monus_zero one)
    refine .impI (h.andE₁.wk.impE ?_)
    exact ((congrMul (.eqRefl _) hc.wk).eqTrans (Common.mul_one_right _)).eqSymm.eqTrans
      (hat.wk.eqSymm.eqTrans .hyp0)

private def greedyStep (W : PTm 2) : PTm 3 :=
  let param := fstT (var 2)
  let p := fstT param
  let N := fstT (sndT param)
  let z := sndT (sndT param)
  let st := var 1
  let k := fstT st
  let M := sndT st
  let d := outsideData p N k M z
  let b := exB (outsideVecBody W) (size p N one) d
  let v := wit (outsideVecBody W) (size p N one) d
  pairT (k + b) (b * horizontal p N k M v + monus one b * M)

/-- Run `t` greedy Steinitz extension steps inside `W` starting from `(k₀, M₀)`. -/
def greedyIter (W : PTm 2) (p N k₀ M₀ z t : PTm n) : PTm n :=
  ap2 (rec2 (sndT (var 0)) (greedyStep W)) t (pairT (pairT p (pairT N z)) (pairT k₀ M₀))

ipra_subst greedyIter

private theorem greedyIter_zero (W : PTm 2) (p N k₀ M₀ z : PTm n) :
    Γ ⊢[PRAAx] greedyIter W p N k₀ M₀ z zero ≐ pairT k₀ M₀ := by
  unfold greedyIter
  refine (rec2_zero _ _ _).eqTrans ?_
  simp only [subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  exact snd_pair _ _

private theorem greedyIter_succ (W : PTm 2) (p N k₀ M₀ z t : PTm n) :
    Γ ⊢[PRAAx] greedyIter W p N k₀ M₀ z (succ t) ≐
      let st := greedyIter W p N k₀ M₀ z t
      let k := fstT st
      let M := sndT st
      let d := outsideData p N k M z
      let b := exB (outsideVecBody W) (size p N one) d
      let v := wit (outsideVecBody W) (size p N one) d
      pairT (k + b) (b * horizontal p N k M v + monus one b * M) := by
  unfold greedyIter
  refine (rec2_succ _ _ _ _).eqTrans ?_
  simp only [greedyStep, subst_pairT, subst_fstT, subst_sndT, PTm.subst_add, PTm.subst_mul,
    PTm.subst_monus, subst_horizontal, subst_size, subst_outsideData, subst_ap2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  let a := fstT (pairT (pairT p (pairT N z)) (pairT k₀ M₀))
  have ha : Γ ⊢[PRAAx] a ≐ pairT p (pairT N z) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT a ≐ p := (fst_congr ha).eqTrans (fst_pair _ _)
  have h1 : Γ ⊢[PRAAx] sndT a ≐ pairT N z := (snd_congr ha).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT a) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have hz : Γ ⊢[PRAAx] sndT (sndT a) ≐ z := (snd_congr h1).eqTrans (snd_pair _ _)
  ipra_rw [hp, hN, hz]
    using [subst_pairT, subst_outsideData, subst_horizontal, subst_size]

/-- Extend an initial split frame `M₀` of width `k₀` inside `W` to a full basis of `W`. -/
def extendFrameIn (W : PTm 2) (p N k₀ M₀ z : PTm n) : PTm n :=
  greedyIter W p N k₀ M₀ z (succ N)

/-- Dimension of the extended frame inside `W`. -/
def extDim (W : PTm 2) (p N k₀ M₀ z : PTm n) : PTm n := fstT (extendFrameIn W p N k₀ M₀ z)

/-- Matrix of the extended frame inside `W`. -/
def extFrame (W : PTm 2) (p N k₀ M₀ z : PTm n) : PTm n := sndT (extendFrameIn W p N k₀ M₀ z)

/-- Complementary columns appended to `M₀` to span `W`. -/
def extComplement (W : PTm 2) (p N k₀ M₀ z : PTm n) : PTm n :=
  quo (extFrame W p N k₀ M₀ z) (size p N k₀)

ipra_subst extendFrameIn [subst_greedyIter]
ipra_subst extDim [subst_extendFrameIn, subst_fstT]
ipra_subst extFrame [subst_extendFrameIn, subst_sndT]
ipra_subst extComplement [subst_extFrame, subst_size]

private theorem allB_colBit_congr {W : PTm 2} {p N k₁ k₂ M₁ M₂ z : PTm n}
    (hk : Γ ⊢[PRAAx] k₁ ≐ k₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] allB (colBit W) k₁ (colBitData p N M₁ z) ≐
      allB (colBit W) k₂ (colBitData p N M₂ z) := by
  ipra_rw [hk, hM] using [subst_colBitData]

private theorem exB_outside_congr {W : PTm 2} {p N k₁ k₂ M₁ M₂ z : PTm n}
    (hk : Γ ⊢[PRAAx] k₁ ≐ k₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] exB (outsideVecBody W) (size p N one) (outsideData p N k₁ M₁ z) ≐
      exB (outsideVecBody W) (size p N one) (outsideData p N k₂ M₂ z) := by
  ipra_rw [hk, hM] using [subst_outsideData]

private theorem spansSubspace_of_saturated {W : PTm 2} {p N d M z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N z)
    (hltM : Γ ⊢[PRAAx] lt M (size p N d))
    (hftM : Γ ⊢[PRAAx] frameTest p N d M ≐ one)
    (hcolsM : Γ ⊢[PRAAx] colsInSubspace W p N d M z)
    (hsat : Γ ⊢[PRAAx] exB (outsideVecBody W) (size p N one) (outsideData p N d M z) ≐ zero) :
    Γ ⊢[PRAAx] spansSubspace W p N d M z := by
  unfold spansSubspace
  ipra_enter [hv] with [hp, hW, hltM, hftM, hcolsM, hsat]
    using [subst_size, subst_inst2, subst_inFrameSpan, subst_colsInSubspace, subst_outsideData]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let d' := Syn.shift d
  let M' := Syn.shift M
  let z' := Syn.shift z
  let vv : PTm (n + 1) := var 0
  refine .andI (.impI ?_) (.impI ?_)
  · let ψ := neg (inst2 W vv z' ≐ zero)
    refine .andI (hv.wk (ψ := ψ)) ?_
    have hz := ex_none (outsideVecBody W) (hsat.wk (ψ := ψ)) (hv.wk (ψ := ψ))
    refine .orE (eqb_cases (mul p' N' N' one (frameResidual p' N' d' M') vv) zero)
      ?_ (eq_of_eqb Prf.hyp0)
    exact .botE _ (((outsideVecBody_ne_zero_iff W p' N' d' M' z' vv).mpr
      (.andI Prf.hyp1 (.impI (one_ne_zero _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans Prf.hyp1))))).impE hz.wk)
  · let ψ := inFrameSpan p' N' d' M' vv
    obtain ⟨c, hc, hmc⟩ := (inFrameSpan_iff_coord hp.andE₁.wk hltM.wk hftM.wk (hv.wk (ψ := ψ))).mp Prf.hyp0
    have hmem := subspace_mul_mem hp.andE₁.wk (hW.wk (ψ := ψ)) (hltM.wk (ψ := ψ)) (hcolsM.wk (ψ := ψ)) hc
    exact .impI (hmem.wk.impE ((congrInst2 W hmc.wk (.eqRefl _)).eqTrans .hyp0))

private theorem horizontal_mul_split {p N k k₀ M v : PTm n}
    (hsp : Γ ⊢[PRAAx] k ≐ k₀ + monus k k₀) :
    Γ ⊢[PRAAx] horizontal p N k M v ≐
      M + size p N k₀ * (size p N (monus k k₀) * v) := by
  have hP1 := (size_congr_k hsp).eqTrans (pw_add (pw p N) k₀ (monus k k₀))
  unfold horizontal Foundations.RuntimeWordAppend.append size
  ipra_rw [hP1]
  ipra_ring

/-- Full specification of constructive greedy frame extension inside a subspace `W`. -/
theorem extendFrameIn_spec {W : PTm 2} {p N k₀ M₀ z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N z)
    (hm₀ : Γ ⊢[PRAAx] lt M₀ (size p N k₀))
    (hf₀ : Γ ⊢[PRAAx] frameTest p N k₀ M₀ ≐ one)
    (hcols₀ : Γ ⊢[PRAAx] colsInSubspace W p N k₀ M₀ z) :
    let d := extDim W p N k₀ M₀ z
    let M := extFrame W p N k₀ M₀ z
    Γ ⊢[PRAAx] le k₀ d ⋏ le d N ⋏ lt M (size p N d) ⋏
      (frameTest p N d M ≐ one) ⋏ (rem M (size p N k₀) ≐ M₀) ⋏
      colsInSubspace W p N d M z ⋏
      spansSubspace W p N d M z := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hall₀ := (colsInSubspace_iff_allB W p N k₀ M₀ z).mp hcols₀
  have hN₀ : Γ ⊢[PRAAx] le k₀ N := width_le_height hp.andE₁ (frameInverse_spec hf₀).andE₂
  have hinv : ∀ t : PTm n,
      let st := greedyIter W p N k₀ M₀ z t
      let k := fstT st
      let M := sndT st
      Γ ⊢[PRAAx] le k₀ k ⋏ le k N ⋏ lt M (size p N k) ⋏
        (frameTest p N k M ≐ one) ⋏ (rem M (size p N k₀) ≐ M₀) ⋏
        (allB (colBit W) k (colBitData p N M z) ≐ one) ⋏
        (le (k₀ + t) k ⋎ (exB (outsideVecBody W) (size p N one) (outsideData p N k M z) ≐ zero)) := by
    intro t
    ipra_induct t
      using [subst_greedyIter, subst_fstT, subst_sndT, subst_size, subst_frameTest,
        subst_colBitData, subst_outsideData]
    · have hs0 : Γ ⊢[PRAAx] greedyIter W p N k₀ M₀ z zero ≐ pairT k₀ M₀ :=
        greedyIter_zero W p N k₀ M₀ z
      have hk0 : Γ ⊢[PRAAx] fstT (greedyIter W p N k₀ M₀ z zero) ≐ k₀ :=
        (fst_congr hs0).eqTrans (fst_pair k₀ M₀)
      have hM0 : Γ ⊢[PRAAx] sndT (greedyIter W p N k₀ M₀ z zero) ≐ M₀ :=
        (snd_congr hs0).eqTrans (snd_pair k₀ M₀)
      have hrem0 : Γ ⊢[PRAAx] rem M₀ (size p N k₀) ≐ M₀ :=
        rem_of_lt (Common.pos_of_one_le (zero_lt N k₀ h1)) hm₀
      exact .andI (le_congr (.eqRefl _) hk0.eqSymm (le_refl k₀))
        (.andI (le_congr hk0.eqSymm (.eqRefl _) hN₀)
          (.andI (lt_congr hM0.eqSymm (size_congr_k hk0.eqSymm) hm₀)
            (.andI ((frameTest_congr_both hk0 hM0).eqTrans hf₀)
              (.andI ((congrAp2 remF hM0 (.eqRefl _)).eqTrans hrem0)
                (.andI ((allB_colBit_congr hk0 hM0).eqTrans hall₀)
                  (.orI₁ (le_congr (add_zero k₀).eqSymm hk0.eqSymm (le_refl k₀))))))))
    · ipra_step [ih] with [hp, h1, hm₀, hf₀, hall₀, hN₀]
        using [subst_greedyIter, subst_fstT, subst_sndT, subst_size, subst_frameTest,
          subst_colBitData, subst_outsideData]
      let p' := Syn.shift p
      let N' := Syn.shift N
      let k₀' := Syn.shift k₀
      let M₀' := Syn.shift M₀
      let z' := Syn.shift z
      let tv : PTm (n + 1) := var 0
      let st := greedyIter W p' N' k₀' M₀' z' tv
      let k := fstT st
      let M := sndT st
      let d := outsideData p' N' k M z'
      let b := exB (outsideVecBody W) (size p' N' one) d
      let v := wit (outsideVecBody W) (size p' N' one) d
      let st' := greedyIter W p' N' k₀' M₀' z' (succ tv)
      have hk_le0 := ih.andE₁
      have hk_leN := ih.andE₂.andE₁
      have hM_lt := ih.andE₂.andE₂.andE₁
      have hM_ft := ih.andE₂.andE₂.andE₂.andE₁
      have hM_rem := ih.andE₂.andE₂.andE₂.andE₂.andE₁
      have hM_cols := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
      have hM_prog := ih.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
      ipra_cases (ex_cases (outsideVecBody W) (size p' N' one) d) as [hb0, hb1]
        with [hp, h1, hk_le0, hk_leN, hM_lt, hM_ft, hM_rem, hM_cols, hM_prog]
      · have hk' : _ ⊢[PRAAx] fstT st' ≐ k :=
          (fst_congr (greedyIter_succ W p' N' k₀' M₀' z' tv)).eqTrans
            ((fst_pair _ _).eqTrans ((congrAdd (.eqRefl k) hb0).eqTrans (add_zero k)))
        have hM' : _ ⊢[PRAAx] sndT st' ≐ M :=
          (snd_congr (greedyIter_succ W p' N' k₀' M₀' z' tv)).eqTrans
            ((snd_pair _ _).eqTrans
              ((congrAdd ((congrMul hb0 (.eqRefl _)).eqTrans (zero_mul _))
                ((congrMul ((congrMonus (.eqRefl one) hb0).eqTrans (monus_zero one)) (.eqRefl M)).eqTrans
                  (one_mul M))).eqTrans (zero_add M)))
        exact .andI (le_congr (.eqRefl _) hk'.eqSymm hk_le0)
          (.andI (le_congr hk'.eqSymm (.eqRefl _) hk_leN)
            (.andI (lt_congr hM'.eqSymm (size_congr_k hk'.eqSymm) hM_lt)
              (.andI ((frameTest_congr_both hk' hM').eqTrans hM_ft)
                (.andI ((congrAp2 remF hM' (.eqRefl _)).eqTrans hM_rem)
                  (.andI ((allB_colBit_congr hk' hM').eqTrans hM_cols)
                    (.orI₂ ((exB_outside_congr hk' hM').eqTrans hb0)))))))
      · have hk' : _ ⊢[PRAAx] fstT st' ≐ succ k :=
          (fst_congr (greedyIter_succ W p' N' k₀' M₀' z' tv)).eqTrans
            ((fst_pair _ _).eqTrans ((congrAdd (.eqRefl k) hb1).eqTrans (succ_eq_add_one k).eqSymm))
        have hM' : _ ⊢[PRAAx] sndT st' ≐ horizontal p' N' k M v :=
          (snd_congr (greedyIter_succ W p' N' k₀' M₀' z' tv)).eqTrans
            ((snd_pair _ _).eqTrans
              ((congrAdd ((congrMul hb1 (.eqRefl _)).eqTrans (one_mul _))
                ((congrMul ((congrMonus (.eqRefl one) hb1).eqTrans (le_refl one)) (.eqRefl M)).eqTrans
                  (zero_mul M))).eqTrans (add_zero _)))
        have hwit := ex_elim (outsideVecBody W) hb1
        have hW_out := (outsideVecBody_ne_zero_iff W p' N' k M z' v).mp hwit.andE₂
        have hft' : _ ⊢[PRAAx] frameTest p' N' (succ k) (horizontal p' N' k M v) ≐ one :=
          steinitz_extend hp hM_lt hM_ft hwit.andE₁ hW_out.andE₂
        have hleN' : _ ⊢[PRAAx] le (succ k) N' :=
          width_le_height hp.andE₁ (frameInverse_spec hft').andE₂
        have hlt' : _ ⊢[PRAAx] lt (horizontal p' N' k M v) (size p' N' (succ k)) :=
          horizontal_lt (succ_eq_add_one k) hM_lt hwit.andE₁
        have hrem' := (congrAp2 remF (horizontal_mul_split (p := p') (N := N') (k := k) (k₀ := k₀') (M := M) (v := v) (eq_add_of_le hk_le0)) (.eqRefl (size p' N' k₀'))).eqTrans
          ((Division.div_mod_add_mul (x := M) (d := size p' N' k₀') (k := size p' N' (monus k k₀') * v) (Common.pos_of_one_le (zero_lt N' k₀' h1))).andE₂.eqTrans hM_rem)
        have hcols' : _ ⊢[PRAAx] allB (colBit W) (succ k)
            (colBitData p' N' (horizontal p' N' k M v) z') ≐ one :=
          (colsInSubspace_iff_allB W p' N' (succ k) (horizontal p' N' k M v) z').mp
            (colsInSubspace_horizontal h1 hM_lt hwit.andE₁
              ((colsInSubspace_iff_allB W p' N' k M z').mpr hM_cols) hW_out.andE₁)
        exact .andI (le_congr (.eqRefl _) hk'.eqSymm (le_trans hk_le0 (le_succ_self k)))
          (.andI (le_congr hk'.eqSymm (.eqRefl _) hleN')
            (.andI (lt_congr hM'.eqSymm (size_congr_k hk'.eqSymm) hlt')
              (.andI ((frameTest_congr_both hk' hM').eqTrans hft')
                (.andI ((congrAp2 remF hM' (.eqRefl _)).eqTrans hrem')
                  (.andI ((allB_colBit_congr hk' hM').eqTrans hcols')
                    (by
                      ipra_cases hM_prog as [hle, hsat] with [hb1, hk']
                      · exact .orI₁ (le_congr (add_succ k₀' tv).eqSymm hk'.eqSymm (Order.succ_le_succ hle))
                      · exact .botE _ (one_ne_zero _ (hb1.eqSymm.eqTrans hsat))))))))
  have hfin := hinv (succ N)
  let d := extDim W p N k₀ M₀ z
  let M := extFrame W p N k₀ M₀ z
  have hle0 := hfin.andE₁
  have hleN := hfin.andE₂.andE₁
  have hltM := hfin.andE₂.andE₂.andE₁
  have hftM := hfin.andE₂.andE₂.andE₂.andE₁
  have hremM := hfin.andE₂.andE₂.andE₂.andE₂.andE₁
  have hcolsM := (colsInSubspace_iff_allB W p N d M z).mpr
    hfin.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hsat : Γ ⊢[PRAAx] exB (outsideVecBody W) (size p N one) (outsideData p N d M z) ≐ zero := by
    ipra_cases hfin.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ as [hle, hz] with [hleN]
    · have hbad : _ ⊢[PRAAx] lt N d :=
        lt_of_le_of_lt (le_add_left N k₀) (le_congr (add_succ k₀ N) (.eqRefl _) hle)
      exact .botE _ (lt_irrefl N _ (lt_of_lt_of_le hbad hleN))
    · exact hz
  have hspans := spansSubspace_of_saturated hp hW hltM hftM hcolsM hsat
  exact .andI hle0 (.andI hleN (.andI hltM (.andI hftM (.andI hremM (.andI hcolsM hspans)))))

/-- Dimension of a subspace `W` of `𝔽_p^N`, computed by greedy frame extension from `0`. -/
def subspaceDim (W : PTm 2) (p N z : PTm n) : PTm n := extDim W p N zero zero z

/-- Canonical basis frame of a subspace `W` of `𝔽_p^N`, computed by greedy frame extension from `0`. -/
def subspaceBasis (W : PTm 2) (p N z : PTm n) : PTm n := extFrame W p N zero zero z

ipra_subst subspaceDim [subst_extDim]
ipra_subst subspaceBasis [subst_extFrame]

/-- `subspaceBasis W p N z` is a split frame of width `d = subspaceDim W p N z ≤ N` whose
columns lie in `W` and which satisfies `spansSubspace W p N d B z`. -/
theorem subspaceBasis_spec {W : PTm 2} {p N z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N z) :
    let d := subspaceDim W p N z
    let B := subspaceBasis W p N z
    Γ ⊢[PRAAx] le d N ⋏ lt B (size p N d) ⋏ (frameTest p N d B ≐ one) ⋏
      colsInSubspace W p N d B z ⋏ spansSubspace W p N d B z := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have h := extendFrameIn_spec hp hW (zero_lt N zero h1)
    (frameTest_zero p N h1) (colsInSubspace_zero W p N zero z)
  exact .andI h.andE₂.andE₁
    (.andI h.andE₂.andE₂.andE₁
      (.andI h.andE₂.andE₂.andE₂.andE₁
        (.andI h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
               h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂)))

private theorem colsInSubspace_right_part {W : PTm 2} {p N k₀ r d M₀ C M z : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hm₀ : Γ ⊢[PRAAx] lt M₀ (size p N k₀))
    (hsp : Γ ⊢[PRAAx] d ≐ k₀ + r)
    (hM_eq : Γ ⊢[PRAAx] M ≐ horizontal p N k₀ M₀ C)
    (hcolsM : Γ ⊢[PRAAx] colsInSubspace W p N d M z) :
    Γ ⊢[PRAAx] colsInSubspace W p N r C z := by
  unfold colsInSubspace
  ipra_enter [hj] with [h1, hm₀, hM_eq, hcolsM, hsp] using [subst_inst2, subst_colVec, subst_horizontal]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let k₀' := Syn.shift k₀
  let M' := Syn.shift M
  let C' := Syn.shift C
  let d' := Syn.shift d
  let z' := Syn.shift z
  let j : PTm (n + 1) := var 0
  have hkj : _ ⊢[PRAAx] lt (k₀' + j) d' :=
    lt_congr (.eqRefl _) hsp.eqSymm (LeanProofs.IPRA.Order.add_lt_add_left k₀' hj)
  have hcol_eq := (colVec_congr_mat hM_eq).eqTrans (colVec_horizontal_right C' j h1 hm₀)
  have hmem := colsInSubspace_at hcolsM hkj
  exact .impI (hmem.wk.impE ((congrInst2 W hcol_eq.wk (.eqRefl z')).eqTrans .hyp0))

private theorem disjoint_of_horizontal_frame {p N k₀ r d M₀ C M : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hm₀ : Γ ⊢[PRAAx] lt M₀ (size p N k₀))
    (hf₀ : Γ ⊢[PRAAx] frameTest p N k₀ M₀ ≐ one)
    (hC_lt : Γ ⊢[PRAAx] lt C (size p N r))
    (hftC : Γ ⊢[PRAAx] frameTest p N r C ≐ one)
    (hsp : Γ ⊢[PRAAx] d ≐ k₀ + r)
    (hM_eq : Γ ⊢[PRAAx] M ≐ horizontal p N k₀ M₀ C)
    (hftM : Γ ⊢[PRAAx] frameTest p N d M ≐ one) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift k₀) (Syn.shift M₀) (var 0) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift C) (var 0) ⟶
      var 0 ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp
  ipra_enter [hv, h0, hC] with [hp, h1, hm₀, hf₀, hC_lt, hftC, hM_eq, hftM, hsp]
    using [subst_size, subst_inFrameSpan, subst_horizontal]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let k₀' := Syn.shift k₀
  let M₀' := Syn.shift M₀
  let r' := Syn.shift r
  let C' := Syn.shift C
  let d' := Syn.shift d
  let M' := Syn.shift M
  obtain ⟨a, ha, hma⟩ := (inFrameSpan_iff_coord hp hm₀ hf₀ hv).mp h0
  obtain ⟨b, hb, hmb⟩ := (inFrameSpan_iff_coord hp hC_lt hftC hv).mp hC
  let neg1 := minus p' (one * one) (unit p' one)
  let nb := minus p' (one * r') b
  let u := vertical p' k₀' r' one a nb
  have hCnb : _ ⊢[PRAAx] mul p' N' r' one C' nb ≐ minus p' (one * N') (var 0) :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' r' one (.eqRefl C')
      (mul_neg_one_eq_minus hp hb).eqSymm).eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N' r' one one C' b neg1 h1).eqSymm.eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' one one hmb (.eqRefl neg1)).eqTrans
          (mul_neg_one_eq_minus hp hv)))
  have hMu : _ ⊢[PRAAx] mul p' N' d' one M' u ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' d' one hM_eq (.eqRefl u)).eqTrans
      ((mul_horizontal_vertical one C' a nb h1 hsp hm₀).eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p' N' one hma hCnb).eqTrans
          (padd_neg_mat h1)))
  have hu0 : _ ⊢[PRAAx] u ≐ zero :=
    frame_cancel hp (frameInverse_spec hftM).andE₂
      (vertical_lt one a nb h1 hsp) (zero_lt d' one h1)
      (hMu.eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N' d' one M' h1).eqSymm)
  have ha0 : _ ⊢[PRAAx] a ≐ zero :=
    (vertical_components h1 ha (minus_lt_size h1) (zero_lt k₀' one h1) (zero_lt r' one h1)
      (hu0.eqTrans (vertical_zero p' k₀' r' one h1 hsp).eqSymm)).andE₁
  exact hma.eqSymm.eqTrans ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' k₀' one (.eqRefl M₀') ha0).eqTrans
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N' k₀' one M₀' h1))

/-- Relative complementation inside a subspace `W`: extending any split frame `M₀` of width `k₀`
in `W` produces a complementary split frame `C` of width `d - k₀` such that `[M₀ | C]` is a
basis frame of `W` with `im(M₀) ∩ im(C) = {0}`. -/
theorem relativeComplement_spec {W : PTm 2} {p N k₀ M₀ z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N z)
    (hm₀ : Γ ⊢[PRAAx] lt M₀ (size p N k₀))
    (hf₀ : Γ ⊢[PRAAx] frameTest p N k₀ M₀ ≐ one)
    (hcols₀ : Γ ⊢[PRAAx] colsInSubspace W p N k₀ M₀ z) :
    let d := extDim W p N k₀ M₀ z
    let M := extFrame W p N k₀ M₀ z
    let C := extComplement W p N k₀ M₀ z
    let r := monus d k₀
    Γ ⊢[PRAAx] le k₀ d ⋏ le d N ⋏ lt C (size p N r) ⋏
      (M ≐ horizontal p N k₀ M₀ C) ⋏
      (frameTest p N d M ≐ one) ⋏ (frameTest p N r C ≐ one) ⋏
      colsInSubspace W p N r C z ⋏
      spansSubspace W p N d M z ⋏
      Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
        inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift k₀) (Syn.shift M₀) (var 0) ⟶
        inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift C) (var 0) ⟶
        var 0 ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have h := extendFrameIn_spec hp hW hm₀ hf₀ hcols₀
  let d := extDim W p N k₀ M₀ z
  let M := extFrame W p N k₀ M₀ z
  let C := extComplement W p N k₀ M₀ z
  let r := monus d k₀
  have hle0 := h.andE₁
  have hleN := h.andE₂.andE₁
  have hltM := h.andE₂.andE₂.andE₁
  have hftM := h.andE₂.andE₂.andE₂.andE₁
  have hremM := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have hcolsM := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hspansM := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hsp := eq_add_of_le hle0
  have hparts := horizontal_parts h1 hsp hltM
  have hC_lt : Γ ⊢[PRAAx] lt C (size p N r) := hparts.andE₂.andE₁
  have hM_eq : Γ ⊢[PRAAx] M ≐ horizontal p N k₀ M₀ C :=
    hparts.andE₂.andE₂.eqSymm.eqTrans (horizontal_eq p N k₀ hremM (.eqRefl C))
  have hft_hor : Γ ⊢[PRAAx] frameTest p N d (horizontal p N k₀ M₀ C) ≐ one :=
    (frameTest_congr_mat hM_eq.eqSymm).eqTrans hftM
  have hftC : Γ ⊢[PRAAx] frameTest p N r C ≐ one :=
    let hp_inv := horizontal_frame_parts hp.andE₁ hsp hm₀ hC_lt hft_hor
    frameTest_of (lowerPart_lt k₀ r N _ h1) hp_inv.andE₂.andE₂
  have hcolsC := colsInSubspace_right_part h1 hm₀ hsp hM_eq hcolsM
  have hdisj := disjoint_of_horizontal_frame hp.andE₁ hm₀ hf₀ hC_lt hftC hsp hM_eq hftM
  exact .andI hle0 (.andI hleN (.andI hC_lt (.andI hM_eq (.andI hftM (.andI hftC
    (.andI hcolsC (.andI hspansM hdisj)))))))

-- ============================================================================
-- Section 3: Exact cardinality, dimension uniqueness, monotonicity & full frames
-- ============================================================================

private theorem retractsVia_frame_into {W : PTm 2} {p N d B L z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hB : Γ ⊢[PRAAx] lt B (size p N d))
    (hf : Γ ⊢[PRAAx] frameTest p N d B ≐ one)
    (hLB : Γ ⊢[PRAAx] mul p d N d L B ≐ unit p d)
    (hspan : Γ ⊢[PRAAx] spansSubspace W p N d B z) :
    Γ ⊢[PRAAx] retractsVia one W leftProduct leftProduct
      (size p d one) (size p N one) zero z (dims p N d one B) (dims p d N one L) := by
  have h1 := le_trans Common.one_le_two hp
  unfold retractsVia
  ipra_enter [hc, hdummy] with [hp, h1, hB, hf, hLB, hspan]
    using [subst_size, subst_dims, subst_inst2, subst_spansSubspace]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let d' := Syn.shift d
  let B' := Syn.shift B
  let L' := Syn.shift L
  let z' := Syn.shift z
  let cv : PTm (n + 1) := var 0
  have hmul_lt := mul_lt N' d' one B' cv h1
  have hin : _ ⊢[PRAAx] inFrameSpan p' N' d' B' (mul p' N' d' one B' cv) :=
    (inFrameSpan_iff_coord hp hB hf hmul_lt).mpr ⟨cv, hc, .eqRefl _⟩
  have hmem := (spansSubspace_iff hspan hmul_lt).mpr hin
  refine .andI (lt_congr (leftProduct_at p' N' d' one B' cv).eqSymm (.eqRefl _) hmul_lt) (.andI ?_ ?_)
  · exact .impI (hmem.wk.impE ((congrInst2 W (leftProduct_at p' N' d' one B' cv).wk.eqSymm (.eqRefl z')).eqTrans .hyp0))
  · exact (congrInst2 leftProduct (leftProduct_at p' N' d' one B' cv) (.eqRefl _)).eqTrans
      ((leftProduct_at p' d' N' one L' _).eqTrans (frame_recovers hp hLB hc))

private theorem retractsVia_frame_back {W : PTm 2} {p N d B L z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hB : Γ ⊢[PRAAx] lt B (size p N d))
    (hf : Γ ⊢[PRAAx] frameTest p N d B ≐ one)
    (hLB : Γ ⊢[PRAAx] mul p d N d L B ≐ unit p d)
    (hspan : Γ ⊢[PRAAx] spansSubspace W p N d B z) :
    Γ ⊢[PRAAx] retractsVia W one leftProduct leftProduct
      (size p N one) (size p d one) z zero (dims p d N one L) (dims p N d one B) := by
  have h1 := le_trans Common.one_le_two hp
  unfold retractsVia
  ipra_enter [hv, hWv] with [hp, h1, hB, hf, hLB, hspan]
    using [subst_size, subst_dims, subst_inst2, subst_spansSubspace]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let d' := Syn.shift d
  let B' := Syn.shift B
  let L' := Syn.shift L
  let vv : PTm (n + 1) := var 0
  have hmul_lt := mul_lt d' N' one L' vv h1
  have hin := (spansSubspace_iff hspan hv).mp hWv
  obtain ⟨c, hc, hmc⟩ := (inFrameSpan_iff_coord hp hB hf hv).mp hin
  have hLc : _ ⊢[PRAAx] mul p' d' N' one L' vv ≐ c :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' d' N' one (.eqRefl L') hmc.eqSymm).eqTrans
      (frame_recovers hp hLB hc)
  have hrec : _ ⊢[PRAAx] mul p' N' d' one B' (mul p' d' N' one L' vv) ≐ vv :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' d' one (.eqRefl B') hLc).eqTrans hmc
  refine .andI (lt_congr (leftProduct_at p' d' N' one L' vv).eqSymm (.eqRefl _) hmul_lt) (.andI ?_ ?_)
  · simp only [inst2, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact .impI (one_ne_zero _ .hyp0)
  exact (congrInst2 leftProduct (leftProduct_at p' d' N' one L' vv) (.eqRefl _)).eqTrans
    ((leftProduct_at p' N' d' one B' _).eqTrans hrec)

/-- Any subspace `W` satisfying `spansSubspace W p N d B z` for a split `d`-frame `B`
has exact cardinality `rank W (size p N one) z ≐ pw p d`. -/
theorem subspace_card_eq_pw {W : PTm 2} {p N d B z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hB : Γ ⊢[PRAAx] lt B (size p N d))
    (hf : Γ ⊢[PRAAx] frameTest p N d B ≐ one)
    (hspan : Γ ⊢[PRAAx] spansSubspace W p N d B z) :
    Γ ⊢[PRAAx] rank W (size p N one) z ≐ pw p d := by
  have hLB := (frameInverse_spec hf).andE₂
  have h_into := retractsVia_frame_into hp hB hf hLB hspan
  have h_back := retractsVia_frame_back hp hB hf hLB hspan
  have hall : Γ ⊢[PRAAx] keepsAll one (size p d one) zero := by
    unfold keepsAll
    ipra_enter [hi]
    simp only [inst2, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact .impI (one_ne_zero _ .hyp0)
  exact (rank_eq_via h_back h_into).eqTrans
    ((rank_of_all hall (le_refl _)).eqTrans (size_one_eq_pw p d))

/-- Indicator for the span of a split frame `M`: nonzero iff `frameResidual M * v = 0`. -/
def spanInd : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let N := fstT (sndT a)
  let k := fstT (sndT (sndT a))
  let M := sndT (sndT (sndT a))
  eqb (mul p N N one (frameResidual p N k M) (var 0)) zero

def spanData (p N k M : PTm n) : PTm n := pairT (pairT p (pairT N (pairT k M))) zero

ipra_subst spanData

private theorem spanInd_at (p N k M v : PTm n) :
    Γ ⊢[PRAAx] inst2 spanInd v (spanData p N k M) ≐
      eqb (mul p N N one (frameResidual p N k M) v) zero := by
  change Γ ⊢[PRAAx] Syn.subst ![v, spanData p N k M] spanInd ≐ _
  simp only [spanInd, spanData, subst_eqb, subst_mul, subst_frameResidual, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  let a := fstT (pairT (pairT p (pairT N (pairT k M))) zero)
  have ha : Γ ⊢[PRAAx] a ≐ pairT p (pairT N (pairT k M)) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT a ≐ p := (fst_congr ha).eqTrans (fst_pair _ _)
  have h1 : Γ ⊢[PRAAx] sndT a ≐ pairT N (pairT k M) := (snd_congr ha).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT a) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT a) ≐ pairT k M := (snd_congr h1).eqTrans (snd_pair _ _)
  have hk : Γ ⊢[PRAAx] fstT (sndT (sndT a)) ≐ k := (fst_congr h2).eqTrans (fst_pair _ _)
  have hM : Γ ⊢[PRAAx] sndT (sndT (sndT a)) ≐ M := (snd_congr h2).eqTrans (snd_pair _ _)
  ipra_rw [hp, hN, hk, hM] using [subst_eqb, subst_mul, subst_frameResidual]

private theorem spanInd_ne_zero_iff (p N k M v : PTm n) :
    (Γ ⊢[PRAAx] neg (inst2 spanInd v (spanData p N k M) ≐ zero)) ↔
    (Γ ⊢[PRAAx] mul p N N one (frameResidual p N k M) v ≐ zero) := by
  have hat := spanInd_at (Γ := Γ) p N k M v
  constructor
  · intro h
    refine .orE (eqb_cases (mul p N N one (frameResidual p N k M) v) zero) ?_ (eq_of_eqb Prf.hyp0)
    exact .botE _ (h.wk.impE (hat.wk.eqTrans Prf.hyp0))
  · intro h
    exact .impI (one_ne_zero _ ((hat.wk.eqTrans (eqb_of_eq h.wk)).eqSymm.eqTrans .hyp0))

/-- Dimension uniqueness: two split frames spanning the same set of vectors in `𝔽_p^N` have equal width. -/
theorem frame_dim_unique {p N d₁ B₁ d₂ B₂ : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hB₁ : Γ ⊢[PRAAx] lt B₁ (size p N d₁)) (hf₁ : Γ ⊢[PRAAx] frameTest p N d₁ B₁ ≐ one)
    (hB₂ : Γ ⊢[PRAAx] lt B₂ (size p N d₂)) (hf₂ : Γ ⊢[PRAAx] frameTest p N d₂ B₂ ≐ one)
    (heq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      ((inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d₁) (Syn.shift B₁) (var 0) ⟶
        inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d₂) (Syn.shift B₂) (var 0)) ⋏
       (inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d₂) (Syn.shift B₂) (var 0) ⟶
        inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d₁) (Syn.shift B₁) (var 0))))) :
    Γ ⊢[PRAAx] d₁ ≐ d₂ := by
  have hsp1 : Γ ⊢[PRAAx] spansSubspace spanInd p N d₁ B₁ (spanData p N d₁ B₁) := by
    unfold spansSubspace
    ipra_enter [hv] using [subst_size, subst_inst2, subst_inFrameSpan, subst_spanData]
    exact .andI (.impI (.andI hv.wk ((spanInd_ne_zero_iff _ _ _ _ _).mp .hyp0)))
      (.impI ((spanInd_ne_zero_iff _ _ _ _ _).mpr Prf.hyp0.andE₂))
  have hsp2 : Γ ⊢[PRAAx] spansSubspace spanInd p N d₂ B₂ (spanData p N d₁ B₁) := by
    unfold spansSubspace
    ipra_enter [hv] with [heq] using [subst_size, subst_inst2, subst_inFrameSpan, subst_spanData]
    have hq0 := Prf.allE (var 0) heq
    simp only [Fm.subst_imp, Fm.subst_and, subst_lt, subst_size, subst_inFrameSpan, subst_one_local,
      Syn.subst_var, Syn.inst_zero, subst_inst_up_shift] at hq0
    have hq := hq0.impE hv
    exact .andI (.impI (hq.andE₁.wk.impE (.andI hv.wk ((spanInd_ne_zero_iff _ _ _ _ _).mp .hyp0))))
      (.impI ((spanInd_ne_zero_iff _ _ _ _ _).mpr (hq.andE₂.wk.impE .hyp0).andE₂))
  have hc1 := subspace_card_eq_pw hp hB₁ hf₁ hsp1
  have hc2 := subspace_card_eq_pw hp hB₂ hf₂ hsp2
  exact pw_eq_inj hp (hc1.eqSymm.eqTrans hc2)

/-- Two split frames spanning the same subspace `W` have the same width. -/
theorem frame_dim_eq_of_spansSubspace {W : PTm 2} {p N d₁ B₁ d₂ B₂ z : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hB₁ : Γ ⊢[PRAAx] lt B₁ (size p N d₁)) (hf₁ : Γ ⊢[PRAAx] frameTest p N d₁ B₁ ≐ one)
    (hsp₁ : Γ ⊢[PRAAx] spansSubspace W p N d₁ B₁ z)
    (hB₂ : Γ ⊢[PRAAx] lt B₂ (size p N d₂)) (hf₂ : Γ ⊢[PRAAx] frameTest p N d₂ B₂ ≐ one)
    (hsp₂ : Γ ⊢[PRAAx] spansSubspace W p N d₂ B₂ z) :
    Γ ⊢[PRAAx] d₁ ≐ d₂ :=
  pw_eq_inj hp ((subspace_card_eq_pw hp hB₁ hf₁ hsp₁).eqSymm.eqTrans
    (subspace_card_eq_pw hp hB₂ hf₂ hsp₂))

/-- Monotonicity of subspace dimension: `U ⊆ W` implies `dim(U) ≤ dim(W)`. -/
theorem subspace_dim_le_of_subset {U W : PTm 2} {p N zU zW : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] isSubspace U p N zU)
    (hW : Γ ⊢[PRAAx] isSubspace W p N zW)
    (hsub : Γ ⊢[PRAAx] subOf U W p N zU zW) :
    Γ ⊢[PRAAx] le (subspaceDim U p N zU) (subspaceDim W p N zW) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have bU := subspaceBasis_spec hp hU
  have bW := subspaceBasis_spec hp hW
  have hcols_W : Γ ⊢[PRAAx] colsInSubspace W p N (subspaceDim U p N zU) (subspaceBasis U p N zU) zW := by
    unfold colsInSubspace
    ipra_enter [hj] with [h1, hsub, bU] using [subst_inst2, subst_colVec]
    exact subOf_at hsub (colVec_lt (Syn.shift p) (Syn.shift N) _ (var 0) h1)
      (colsInSubspace_at bU.andE₂.andE₂.andE₂.andE₁ hj)
  have rE := relativeComplement_spec hp hW bU.andE₂.andE₁ bU.andE₂.andE₂.andE₁ hcols_W
  have hM_lt : Γ ⊢[PRAAx] lt (extFrame W p N (subspaceDim U p N zU) (subspaceBasis U p N zU) zW)
      (size p N (extDim W p N (subspaceDim U p N zU) (subspaceBasis U p N zU) zW)) :=
    lt_congr rE.andE₂.andE₂.andE₂.andE₁.eqSymm (.eqRefl _)
      (horizontal_lt (eq_add_of_le rE.andE₁) bU.andE₂.andE₁ rE.andE₂.andE₂.andE₁)
  have hdeq := frame_dim_eq_of_spansSubspace hp.andE₁
    hM_lt rE.andE₂.andE₂.andE₂.andE₂.andE₁ rE.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    bW.andE₂.andE₁ bW.andE₂.andE₂.andE₁ bW.andE₂.andE₂.andE₂.andE₂
  exact le_congr (.eqRefl _) hdeq rE.andE₁

/-- Equality of subspaces from inclusion and equal dimension: `U ⊆ W` and `dim(U) = dim(W)` imply `W ⊆ U`. -/
theorem subspace_eq_of_subset_dim_eq {U W : PTm 2} {p N zU zW : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] isSubspace U p N zU)
    (hW : Γ ⊢[PRAAx] isSubspace W p N zW)
    (hsub : Γ ⊢[PRAAx] subOf U W p N zU zW)
    (hdim : Γ ⊢[PRAAx] subspaceDim U p N zU ≐ subspaceDim W p N zW) :
    Γ ⊢[PRAAx] subOf W U p N zW zU := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have bU := subspaceBasis_spec hp hU
  have bW := subspaceBasis_spec hp hW
  have hcols_W : Γ ⊢[PRAAx] colsInSubspace W p N (subspaceDim U p N zU) (subspaceBasis U p N zU) zW := by
    unfold colsInSubspace
    ipra_enter [hj] with [h1, hsub, bU] using [subst_inst2, subst_colVec]
    exact subOf_at hsub (colVec_lt (Syn.shift p) (Syn.shift N) _ (var 0) h1)
      (colsInSubspace_at bU.andE₂.andE₂.andE₂.andE₁ hj)
  have rE := relativeComplement_spec hp hW bU.andE₂.andE₁ bU.andE₂.andE₂.andE₁ hcols_W
  have hM_lt : Γ ⊢[PRAAx] lt (extFrame W p N (subspaceDim U p N zU) (subspaceBasis U p N zU) zW)
      (size p N (extDim W p N (subspaceDim U p N zU) (subspaceBasis U p N zU) zW)) :=
    lt_congr rE.andE₂.andE₂.andE₂.andE₁.eqSymm (.eqRefl _)
      (horizontal_lt (eq_add_of_le rE.andE₁) bU.andE₂.andE₁ rE.andE₂.andE₂.andE₁)
  have hdeq := frame_dim_eq_of_spansSubspace hp.andE₁
    hM_lt rE.andE₂.andE₂.andE₂.andE₂.andE₁ rE.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    bW.andE₂.andE₁ bW.andE₂.andE₂.andE₁ bW.andE₂.andE₂.andE₂.andE₂
  have hd_eq_U : Γ ⊢[PRAAx] extDim W p N (subspaceDim U p N zU) (subspaceBasis U p N zU) zW ≐
      subspaceDim U p N zU := hdeq.eqTrans hdim.eqSymm
  have hr0 : Γ ⊢[PRAAx] monus (extDim W p N (subspaceDim U p N zU) (subspaceBasis U p N zU) zW)
      (subspaceDim U p N zU) ≐ zero :=
    (congrMonus hd_eq_U (.eqRefl _)).eqTrans (monus_self _)
  have hC0 : Γ ⊢[PRAAx] extComplement W p N (subspaceDim U p N zU) (subspaceBasis U p N zU) zW ≐ zero :=
    eq_zero_of_lt_one (lt_congr (.eqRefl _) ((size_congr_k hr0).eqTrans (size_zero_eq_one p N))
      rE.andE₂.andE₂.andE₁)
  have hM_eq_BU : Γ ⊢[PRAAx] extFrame W p N (subspaceDim U p N zU) (subspaceBasis U p N zU) zW ≐
      subspaceBasis U p N zU :=
    rE.andE₂.andE₂.andE₂.andE₁.eqTrans
      (by
        unfold horizontal Foundations.RuntimeWordAppend.append
        exact (congrAdd (.eqRefl _) (congrMul hC0 (.eqRefl _))).eqTrans
          ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)))
  unfold subOf
  ipra_enter [hv, hWv] with [bU, rE, hd_eq_U, hM_eq_BU]
    using [subst_size, subst_inst2, subst_subspaceDim, subst_subspaceBasis, subst_extDim, subst_extFrame]
  have hinM := (spansSubspace_iff rE.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ hv).mp hWv
  refine (spansSubspace_iff bU.andE₂.andE₂.andE₂.andE₂ hv).mpr ?_
  unfold inFrameSpan at hinM ⊢
  ipra_rw [hd_eq_U, hM_eq_BU] at hinM using [subst_mul, subst_frameResidual]
  exact hinM

/-- Every full-width split frame `B` of shape `N × N` is an invertible basis change in `GL_N(𝔽_p)`
whose residual projector vanishes identically. -/
theorem basisChange_of_full_frame {p N B : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hB : Γ ⊢[PRAAx] lt B (size p N N))
    (hf : Γ ⊢[PRAAx] frameTest p N N B ≐ one) :
    Γ ⊢[PRAAx] basisChange p N B (frameInverse p N N B) ⋏
      (frameResidual p N N B ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp
  have hinv := frameInverse_spec hf
  have hrev := reverse_inverse hp hB hinv.andE₂
  have hres : Γ ⊢[PRAAx] frameResidual p N N B ≐ zero := by
    unfold frameResidual residual
    have h0 : Γ ⊢[PRAAx] add p N N (mul p N N N B (frameInverse p N N B))
        (sub p N N (unit p N) (mul p N N N B (frameInverse p N N B))) ≐ unit p N :=
      add_sub_left _ h1 (unit_lt N h1)
    have h1' : Γ ⊢[PRAAx] add p N N (sub p N N (unit p N) (mul p N N N B (frameInverse p N N B)))
        (unit p N) ≐ add p N N zero (unit p N) :=
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm N N _ _ h1).eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p N N hrev.eqSymm (.eqRefl _)).eqTrans
          (h0.eqTrans ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 (unit_lt N h1)).eqSymm.eqTrans
            (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm N N (unit p N) zero h1))))
    exact LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_cancel h1 (sub_lt N N _ _ h1) (zero_lt N N h1) h1'
  exact .andI (.andI hB hinv) hres

-- ============================================================================
-- Section 4: Lattice operations, modular law, Grassmann identity & 2D cells
-- ============================================================================

/-- The span of any split frame `M` is a subspace of `𝔽_p^N`. -/
theorem spanInd_isSubspace {p N k M : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] isSubspace spanInd p N (spanData p N k M) := by
  have h1 := le_trans Common.one_le_two hp
  refine .andI ((spanInd_ne_zero_iff p N k M zero).mpr (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N N one _ h1)) ?_
  ipra_enter [hu, hWu, hv, hWv] with [h1] using [subst_size, subst_inst2, subst_spanData]
  have hu0 := (spanInd_ne_zero_iff _ _ _ _ _).mp hWu
  have hv0 := (spanInd_ne_zero_iff _ _ _ _ _).mp hWv
  let p' := Syn.shift (Syn.shift p)
  let N' := Syn.shift (Syn.shift N)
  let k' := Syn.shift (Syn.shift k)
  let M' := Syn.shift (Syn.shift M)
  let u : PTm (n + 2) := var 1
  let v : PTm (n + 2) := var 0
  exact (spanInd_ne_zero_iff _ _ _ _ _).mpr
    ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_add N' N' one (frameResidual p' N' k' M') u v h1).eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p' N' one hu0 hv0).eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 (zero_lt N' one h1))))

/-- Intersection indicator of two subspaces `W₁(·, z₁)` and `W₂(·, z₂)`. -/
def interInd (W₁ W₂ : PTm 2) : PTm 2 :=
  inst2 W₁ (var 0) (fstT (var 1)) * inst2 W₂ (var 0) (sndT (var 1))

private theorem interInd_at (W₁ W₂ : PTm 2) (v z₁ z₂ : PTm n) :
    Γ ⊢[PRAAx] inst2 (interInd W₁ W₂) v (pairT z₁ z₂) ≐ inst2 W₁ v z₁ * inst2 W₂ v z₂ := by
  change Γ ⊢[PRAAx] Syn.subst ![v, pairT z₁ z₂] (interInd W₁ W₂) ≐ _
  simp only [interInd, PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (congrInst2 W₁ (.eqRefl v) (fst_pair z₁ z₂)) (congrInst2 W₂ (.eqRefl v) (snd_pair z₁ z₂))

theorem interInd_ne_zero_iff (W₁ W₂ : PTm 2) (v z₁ z₂ : PTm n) :
    (Γ ⊢[PRAAx] neg (inst2 (interInd W₁ W₂) v (pairT z₁ z₂) ≐ zero)) ↔
    (Γ ⊢[PRAAx] neg (inst2 W₁ v z₁ ≐ zero) ⋏ neg (inst2 W₂ v z₂ ≐ zero)) := by
  have hat := interInd_at (Γ := Γ) W₁ W₂ v z₁ z₂
  constructor
  · intro h
    exact Order.factors_ne_zero (.impI (h.wk.impE (hat.wk.eqTrans .hyp0)))
  · intro h
    exact .impI ((nat_mul_ne_zero h.andE₁ h.andE₂).wk.impE (hat.wk.eqSymm.eqTrans .hyp0))

/-- Intersection of two subspaces is a subspace. -/
theorem interInd_isSubspace {W₁ W₂ : PTm 2} {p N z₁ z₂ : PTm n}
    (h₁ : Γ ⊢[PRAAx] isSubspace W₁ p N z₁)
    (h₂ : Γ ⊢[PRAAx] isSubspace W₂ p N z₂) :
    Γ ⊢[PRAAx] isSubspace (interInd W₁ W₂) p N (pairT z₁ z₂) := by
  refine .andI ((interInd_ne_zero_iff W₁ W₂ zero z₁ z₂).mpr
    (.andI (isSubspace_zero h₁) (isSubspace_zero h₂))) ?_
  ipra_enter [hu, hWu, hv, hWv] with [h₁, h₂] using [subst_size, subst_inst2, subst_add, subst_pairT]
  have pu := (interInd_ne_zero_iff W₁ W₂ _ _ _).mp hWu
  have pv := (interInd_ne_zero_iff W₁ W₂ _ _ _).mp hWv
  exact (interInd_ne_zero_iff W₁ W₂ _ _ _).mpr
    (.andI (isSubspace_add h₁ hu pu.andE₁ hv pv.andE₁)
           (isSubspace_add h₂ hu pu.andE₂ hv pv.andE₂))

/-- Witness body for `v ∈ W₁ + W₂`: `u ∈ W₁` and `v - u ∈ W₂`. -/
private def sumWitBody (W₁ W₂ : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let N := fstT (sndT a)
  let v := fstT (sndT (sndT a))
  let z₁ := fstT (sndT (sndT (sndT a)))
  let z₂ := sndT (sndT (sndT (sndT a)))
  inst2 W₁ (var 0) z₁ * inst2 W₂ (sub p N one v (var 0)) z₂

private def sumWitData (p N v z₁ z₂ : PTm n) : PTm n :=
  pairT (pairT p (pairT N (pairT v (pairT z₁ z₂)))) zero

ipra_subst sumWitData

private theorem sumWitBody_at (W₁ W₂ : PTm 2) (p N v z₁ z₂ u : PTm n) :
    Γ ⊢[PRAAx] inst2 (sumWitBody W₁ W₂) u (sumWitData p N v z₁ z₂) ≐
      inst2 W₁ u z₁ * inst2 W₂ (sub p N one v u) z₂ := by
  change Γ ⊢[PRAAx] Syn.subst ![u, sumWitData p N v z₁ z₂] (sumWitBody W₁ W₂) ≐ _
  simp only [sumWitBody, sumWitData, PTm.subst_mul, subst_inst2, subst_sub, subst_fstT, subst_sndT,
    subst_one_local, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let a := fstT (pairT (pairT p (pairT N (pairT v (pairT z₁ z₂)))) zero)
  have ha : Γ ⊢[PRAAx] a ≐ pairT p (pairT N (pairT v (pairT z₁ z₂))) := fst_pair _ _
  have hp : Γ ⊢[PRAAx] fstT a ≐ p := (fst_congr ha).eqTrans (fst_pair _ _)
  have h1 : Γ ⊢[PRAAx] sndT a ≐ pairT N (pairT v (pairT z₁ z₂)) := (snd_congr ha).eqTrans (snd_pair _ _)
  have hN : Γ ⊢[PRAAx] fstT (sndT a) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT a) ≐ pairT v (pairT z₁ z₂) := (snd_congr h1).eqTrans (snd_pair _ _)
  have hv : Γ ⊢[PRAAx] fstT (sndT (sndT a)) ≐ v := (fst_congr h2).eqTrans (fst_pair _ _)
  have h3 : Γ ⊢[PRAAx] sndT (sndT (sndT a)) ≐ pairT z₁ z₂ := (snd_congr h2).eqTrans (snd_pair _ _)
  have hz₁ : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT a))) ≐ z₁ := (fst_congr h3).eqTrans (fst_pair _ _)
  have hz₂ : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT a))) ≐ z₂ := (snd_congr h3).eqTrans (snd_pair _ _)
  refine congrMul (congrInst2 W₁ (.eqRefl u) hz₁) (congrInst2 W₂ ?_ hz₂)
  ipra_rw [hp, hN, hv] using [subst_sub]

/-- Sum indicator of two subspaces `W₁(·, z₁)` and `W₂(·, z₂)`. -/
def sumInd (W₁ W₂ : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let N := fstT (sndT a)
  let z₁ := fstT (sndT (sndT a))
  let z₂ := sndT (sndT (sndT a))
  exB (sumWitBody W₁ W₂) (size p N one) (sumWitData p N (var 0) z₁ z₂)

def sumData (p N z₁ z₂ : PTm n) : PTm n :=
  pairT (pairT p (pairT N (pairT z₁ z₂))) zero

ipra_subst sumData

private theorem sumInd_at (W₁ W₂ : PTm 2) (p N z₁ z₂ v : PTm n) :
    Γ ⊢[PRAAx] inst2 (sumInd W₁ W₂) v (sumData p N z₁ z₂) ≐
      exB (sumWitBody W₁ W₂) (size p N one) (sumWitData p N v z₁ z₂) := by
  unfold sumData
  ipra_eval [sumInd, subst_size, subst_sumWitData, subst_ap2]

theorem sumInd_intro {W₁ W₂ : PTm 2} {p N z₁ z₂ u w : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hu : Γ ⊢[PRAAx] lt u (size p N one))
    (hWu : Γ ⊢[PRAAx] neg (inst2 W₁ u z₁ ≐ zero))
    (hw : Γ ⊢[PRAAx] lt w (size p N one))
    (hWw : Γ ⊢[PRAAx] neg (inst2 W₂ w z₂ ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (sumInd W₁ W₂) (add p N one u w) (sumData p N z₁ z₂) ≐ zero) := by
  have hsub := sub_add_left u hp hw
  have hbit : Γ ⊢[PRAAx] neg (inst2 (sumWitBody W₁ W₂) u
      (sumWitData p N (add p N one u w) z₁ z₂) ≐ zero) :=
    .impI ((nat_mul_ne_zero hWu
      (.impI (hWw.wk.impE ((congrInst2 W₂ hsub.wk.eqSymm (.eqRefl z₂)).eqTrans .hyp0)))).wk.impE
      ((sumWitBody_at W₁ W₂ p N (add p N one u w) z₁ z₂ u).wk.eqSymm.eqTrans .hyp0))
  have hex := (sumInd_at W₁ W₂ p N z₁ z₂ (add p N one u w)).eqTrans
    (ex_intro (sumWitBody W₁ W₂) hbit hu)
  exact .impI (one_ne_zero _ (hex.wk.eqSymm.eqTrans .hyp0))

theorem sumInd_elim {W₁ W₂ : PTm 2} {p N z₁ z₂ v : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (h : Γ ⊢[PRAAx] neg (inst2 (sumInd W₁ W₂) v (sumData p N z₁ z₂) ≐ zero)) :
    let u := wit (sumWitBody W₁ W₂) (size p N one) (sumWitData p N v z₁ z₂)
    let w := sub p N one v u
    Γ ⊢[PRAAx] lt u (size p N one) ⋏ lt w (size p N one) ⋏
      (add p N one u w ≐ v) ⋏
      neg (inst2 W₁ u z₁ ≐ zero) ⋏ neg (inst2 W₂ w z₂ ≐ zero) := by
  have h1 : Γ ⊢[PRAAx] exB (sumWitBody W₁ W₂) (size p N one) (sumWitData p N v z₁ z₂) ≐ one := by
    ipra_cases (ex_cases (sumWitBody W₁ W₂) (size p N one) (sumWitData p N v z₁ z₂)) as [hz, ho]
    · exact .botE _ (h.wk.impE ((sumInd_at W₁ W₂ p N z₁ z₂ v).eqTrans hz))
    · exact ho
  have hw := ex_elim (sumWitBody W₁ W₂) h1
  have hfac := Order.factors_ne_zero (.impI (hw.andE₂.wk.impE
    ((sumWitBody_at W₁ W₂ p N v z₁ z₂ _).wk.eqTrans .hyp0)))
  exact .andI hw.andE₁
    (.andI (sub_lt N one v _ hp)
      (.andI (add_sub_left _ hp hv)
        (.andI hfac.andE₁ hfac.andE₂)))

/-- Sum of two subspaces is a subspace. -/
theorem sumInd_isSubspace {W₁ W₂ : PTm 2} {p N z₁ z₂ : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (h₁ : Γ ⊢[PRAAx] isSubspace W₁ p N z₁)
    (h₂ : Γ ⊢[PRAAx] isSubspace W₂ p N z₂) :
    Γ ⊢[PRAAx] isSubspace (sumInd W₁ W₂) p N (sumData p N z₁ z₂) := by
  have h0 := sumInd_intro hp (zero_lt N one hp) (isSubspace_zero h₁)
    (zero_lt N one hp) (isSubspace_zero h₂)
  refine .andI (.impI (h0.wk.impE ((congrInst2 (sumInd W₁ W₂)
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero hp (zero_lt N one hp)).wk (.eqRefl _)).eqTrans .hyp0))) ?_
  ipra_enter [hv₁, hS₁, hv₂, hS₂] with [hp, h₁, h₂]
    using [subst_size, subst_inst2, subst_add, subst_sumData]
  have e₁ := sumInd_elim hp hv₁ hS₁
  have e₂ := sumInd_elim hp hv₂ hS₂
  let p' := Syn.shift (Syn.shift p)
  let N' := Syn.shift (Syn.shift N)
  have hsum := sumInd_intro hp
    (add_lt N' one _ _ hp)
    (isSubspace_add h₁ e₁.andE₁ e₁.andE₂.andE₂.andE₂.andE₁
      e₂.andE₁ e₂.andE₂.andE₂.andE₂.andE₁)
    (add_lt N' one _ _ hp)
    (isSubspace_add h₂ e₁.andE₂.andE₁ e₁.andE₂.andE₂.andE₂.andE₂
      e₂.andE₂.andE₁ e₂.andE₂.andE₂.andE₂.andE₂)
  have heq : _ ⊢[PRAAx] add p' N' one (add p' N' one _ _) (add p' N' one _ _) ≐
      add p' N' one (var 1) (var 0) :=
    (add_exchange N' one _ _ _ _ hp).eqTrans
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p' N' one e₁.andE₂.andE₂.andE₁ e₂.andE₂.andE₂.andE₁)
  exact .impI (hsum.wk.impE ((congrInst2 (sumInd W₁ W₂) heq.wk (.eqRefl _)).eqTrans .hyp0))

/-- Modular law for subspaces of `𝔽_p^N`: if `A ⊆ C`, then `(A + B) ∩ C = A + (B ∩ C)`. -/
theorem subspace_modular_law {A B C : PTm 2} {p N zA zB zC v : PTm n}
    (hp : Γ ⊢[PRAAx] le two p)
    (hC : Γ ⊢[PRAAx] isSubspace C p N zC)
    (hAC : Γ ⊢[PRAAx] subOf A C p N zA zC)
    (hv : Γ ⊢[PRAAx] lt v (size p N one)) :
    (Γ ⊢[PRAAx] neg (inst2 (interInd (sumInd A B) C) v (pairT (sumData p N zA zB) zC) ≐ zero)) ↔
    (Γ ⊢[PRAAx] neg (inst2 (sumInd A (interInd B C)) v (sumData p N zA (pairT zB zC)) ≐ zero)) := by
  have h1 := le_trans Common.one_le_two hp
  constructor
  · intro h
    have hp' := (interInd_ne_zero_iff (sumInd A B) C v (sumData p N zA zB) zC).mp h
    have e := sumInd_elim h1 hv hp'.andE₁
    let a := wit (sumWitBody A B) (size p N one) (sumWitData p N v zA zB)
    let b := sub p N one v a
    have ha_lt := e.andE₁
    have hb_lt := e.andE₂.andE₁
    have hab := e.andE₂.andE₂.andE₁
    have hAa := e.andE₂.andE₂.andE₂.andE₁
    have hBb := e.andE₂.andE₂.andE₂.andE₂
    have hCa := subOf_at hAC ha_lt hAa
    have hna := subspace_neg_mem hp hC ha_lt hCa
    have hb_C : Γ ⊢[PRAAx] neg (inst2 C b zC ≐ zero) :=
      isSubspace_add hC hv hp'.andE₂ (minus_lt_size h1) hna
    have hBCb := (interInd_ne_zero_iff B C b zB zC).mpr (.andI hBb hb_C)
    have hin := sumInd_intro h1 ha_lt hAa hb_lt hBCb
    exact .impI (hin.wk.impE ((congrInst2 (sumInd A (interInd B C)) hab.wk (.eqRefl _)).eqTrans .hyp0))
  · intro h
    have e := sumInd_elim h1 hv h
    have hpair := (interInd_ne_zero_iff B C _ zB zC).mp e.andE₂.andE₂.andE₂.andE₂
    have hsum := sumInd_intro h1 e.andE₁ e.andE₂.andE₂.andE₂.andE₁ e.andE₂.andE₁ hpair.andE₁
    have hsum' : Γ ⊢[PRAAx] neg (inst2 (sumInd A B) v (sumData p N zA zB) ≐ zero) :=
      .impI (hsum.wk.impE ((congrInst2 (sumInd A B) e.andE₂.andE₂.andE₁.wk (.eqRefl _)).eqTrans .hyp0))
    have hCv := isSubspace_add hC e.andE₁ (subOf_at hAC e.andE₁ e.andE₂.andE₂.andE₂.andE₁)
      e.andE₂.andE₁ hpair.andE₂
    have hCv' : Γ ⊢[PRAAx] neg (inst2 C v zC ≐ zero) :=
      .impI (hCv.wk.impE ((congrInst2 C e.andE₂.andE₂.andE₁.wk (.eqRefl _)).eqTrans .hyp0))
    exact (interInd_ne_zero_iff (sumInd A B) C v (sumData p N zA zB) zC).mpr (.andI hsum' hCv')

/-- Horizontal concatenation of two split frames with trivially intersecting column spans
is a split frame of width `d₁ + d₂` spanning their sum. -/
theorem directSum_frame_of_disjoint {p N d₁ M₁ d₂ M₂ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hM₁ : Γ ⊢[PRAAx] lt M₁ (size p N d₁)) (hf₁ : Γ ⊢[PRAAx] frameTest p N d₁ M₁ ≐ one)
    (hM₂ : Γ ⊢[PRAAx] lt M₂ (size p N d₂)) (hf₂ : Γ ⊢[PRAAx] frameTest p N d₂ M₂ ≐ one)
    (hdisj : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d₁) (Syn.shift M₁) (var 0) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d₂) (Syn.shift M₂) (var 0) ⟶
      var 0 ≐ zero)) :
    Γ ⊢[PRAAx] frameTest p N (d₁ + d₂) (horizontal p N d₁ M₁ M₂) ≐ one := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  refine frame_of_trivial_kernel hp (horizontal_lt (.eqRefl (d₁ + d₂)) hM₁ hM₂) ?_
  ipra_enter [hc, hzero] with [hp, h1, hM₁, hf₁, hM₂, hf₂, hdisj]
    using [subst_size, subst_mul, subst_horizontal]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let d₁' := Syn.shift d₁
  let M₁' := Syn.shift M₁
  let d₂' := Syn.shift d₂
  let M₂' := Syn.shift M₂
  let cv : PTm (n + 1) := var 0
  let c₁ := upperPart p' d₁' d₂' one cv
  let c₂ := lowerPart p' d₁' d₂' one cv
  have hc₁ := upperPart_lt d₁' d₂' one cv h1
  have hc₂ := lowerPart_lt d₁' d₂' one cv h1
  have hsum : _ ⊢[PRAAx] add p' N' one (mul p' N' d₁' one M₁' c₁) (mul p' N' d₂' one M₂' c₂) ≐ zero :=
    (mul_horizontal_vertical one M₂' c₁ c₂ h1 (.eqRefl (d₁' + d₂')) hM₁).eqSymm.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' (d₁' + d₂') one (.eqRefl _) (vertical_parts h1 (.eqRefl (d₁' + d₂')) hc)).eqTrans hzero)
  let v := mul p' N' d₁' one M₁' c₁
  have hv_lt := mul_lt N' d₁' one M₁' c₁ h1
  have hw_lt := mul_lt N' d₂' one M₂' c₂ h1
  let w := mul p' N' d₂' one M₂' c₂
  have hneg_neg : _ ⊢[PRAAx] minus p' (one * N') w ≐ v :=
    LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_cancel h1 (minus_lt_size h1) hv_lt
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm N' one (minus p' (one * N') w) w h1).eqTrans
        ((padd_neg_mat h1).eqTrans hsum.eqSymm))
  have hv_eq_neg : _ ⊢[PRAAx] v ≐
      mul p' N' d₂' one M₂' (mul p' d₂' one one c₂ (minus p' (one * one) (unit p' one))) :=
    hneg_neg.eqSymm.eqTrans
      ((mul_neg_one_eq_minus hp.andE₁ hw_lt).eqSymm.eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N' d₂' one one M₂' c₂ _ h1))
  have hin1 : _ ⊢[PRAAx] inFrameSpan p' N' d₁' M₁' v :=
    (inFrameSpan_iff_coord hp.andE₁ hM₁ hf₁ hv_lt).mpr ⟨c₁, hc₁, .eqRefl v⟩
  have hin2 : _ ⊢[PRAAx] inFrameSpan p' N' d₂' M₂' v :=
    (inFrameSpan_iff_coord hp.andE₁ hM₂ hf₂ hv_lt).mpr
      ⟨mul p' d₂' one one c₂ (minus p' (one * one) (unit p' one)), mul_lt d₂' one one c₂ _ h1, hv_eq_neg.eqSymm⟩
  have hq := Prf.allE v hdisj
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_inFrameSpan, subst_one_local,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_inst_up_shift, ConciseIPRA.PTm.subst_zero] at hq
  have hv0 := ((hq.impE hv_lt).impE hin1).impE hin2
  have hw0 : _ ⊢[PRAAx] w ≐ zero :=
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1 hw_lt).eqSymm.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_comm N' one w zero h1).eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p' N' one hv0.eqSymm (.eqRefl w)).eqTrans hsum))
  have hc₁_0 : _ ⊢[PRAAx] c₁ ≐ zero :=
    frame_cancel hp.andE₁ (frameInverse_spec hf₁).andE₂ hc₁ (zero_lt d₁' one h1)
      (hv0.eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N' d₁' one M₁' h1).eqSymm)
  have hc₂_0 : _ ⊢[PRAAx] c₂ ≐ zero :=
    frame_cancel hp.andE₁ (frameInverse_spec hf₂).andE₂ hc₂ (zero_lt d₂' one h1)
      (hw0.eqTrans (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N' d₂' one M₂' h1).eqSymm)
  exact (vertical_parts h1 (.eqRefl (d₁' + d₂')) hc).eqSymm.eqTrans
    ((vertical_eq p' d₁' d₂' one hc₁_0 hc₂_0).eqTrans (vertical_zero p' d₁' d₂' one h1 (.eqRefl (d₁' + d₂'))))

private theorem colsInSubspace_inter_left {U W : PTm 2} {p N d B zU zW : PTm n}
    (h : Γ ⊢[PRAAx] colsInSubspace (interInd U W) p N d B (pairT zU zW)) :
    Γ ⊢[PRAAx] colsInSubspace U p N d B zU := by
  unfold colsInSubspace
  ipra_enter [hj] with [h] using [subst_inst2, subst_colVec, subst_pairT]
  exact ((interInd_ne_zero_iff U W _ (Syn.shift zU) (Syn.shift zW)).mp
    (colsInSubspace_at h hj)).andE₁

private theorem colsInSubspace_inter_right {U W : PTm 2} {p N d B zU zW : PTm n}
    (h : Γ ⊢[PRAAx] colsInSubspace (interInd U W) p N d B (pairT zU zW)) :
    Γ ⊢[PRAAx] colsInSubspace W p N d B zW := by
  unfold colsInSubspace
  ipra_enter [hj] with [h] using [subst_inst2, subst_colVec, subst_pairT]
  exact ((interInd_ne_zero_iff U W _ (Syn.shift zU) (Syn.shift zW)).mp
    (colsInSubspace_at h hj)).andE₂

private theorem disjoint_extend_complement {U W : PTm 2} {p N d₀ B₀ dU MU rW CW zU zW : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] isSubspace W p N zW)
    (hB₀_sp : Γ ⊢[PRAAx] spansSubspace (interInd U W) p N d₀ B₀ (pairT zU zW))
    (hMU_sp : Γ ⊢[PRAAx] spansSubspace U p N dU MU zU)
    (hCW_lt : Γ ⊢[PRAAx] lt CW (size p N rW))
    (hCW_ft : Γ ⊢[PRAAx] frameTest p N rW CW ≐ one)
    (hCW_cols : Γ ⊢[PRAAx] colsInSubspace W p N rW CW zW)
    (hdisj_W : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift d₀) (Syn.shift B₀) (var 0) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift rW) (Syn.shift CW) (var 0) ⟶
      var 0 ≐ zero)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p N one)) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift dU) (Syn.shift MU) (var 0) ⟶
      inFrameSpan (Syn.shift p) (Syn.shift N) (Syn.shift rW) (Syn.shift CW) (var 0) ⟶
      var 0 ≐ zero) := by
  ipra_enter [hv, hinU, hinC] with [hp, hW, hCW_lt, hCW_ft, hCW_cols, hMU_sp, hB₀_sp, hdisj_W]
    using [subst_size, subst_inFrameSpan, subst_pairT, subst_spansSubspace]
  let vv : PTm (n + 1) := var 0
  have hUv := (spansSubspace_iff hMU_sp hv).mpr hinU
  obtain ⟨c, hc, hmc⟩ := (inFrameSpan_iff_coord hp.andE₁ hCW_lt hCW_ft hv).mp hinC
  have hWv : _ ⊢[PRAAx] neg (inst2 W vv (Syn.shift zW) ≐ zero) :=
    .impI ((subspace_mul_mem hp.andE₁ hW hCW_lt hCW_cols hc).wk.impE
      ((congrInst2 W hmc.wk (.eqRefl (Syn.shift zW))).eqTrans .hyp0))
  have hIv := (interInd_ne_zero_iff U W vv (Syn.shift zU) (Syn.shift zW)).mpr (.andI hUv hWv)
  have hinB₀ := (spansSubspace_iff hB₀_sp hv).mp hIv
  have hq := Prf.allE vv hdisj_W
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_size, subst_inFrameSpan, subst_one_local,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_inst_up_shift, ConciseIPRA.PTm.subst_zero] at hq
  exact ((hq.impE hv).impE hinB₀).impE hinC

private theorem spansSubspace_directSum {U W : PTm 2}
    {p N d₀ B₀ dU MU dW MW rW CW zU zW : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] isSubspace U p N zU)
    (hW : Γ ⊢[PRAAx] isSubspace W p N zW)
    (hB₀_lt : Γ ⊢[PRAAx] lt B₀ (size p N d₀))
    (hB₀_U : Γ ⊢[PRAAx] colsInSubspace U p N d₀ B₀ zU)
    (hMU_lt : Γ ⊢[PRAAx] lt MU (size p N dU))
    (hMU_ft : Γ ⊢[PRAAx] frameTest p N dU MU ≐ one)
    (hMU_cols : Γ ⊢[PRAAx] colsInSubspace U p N dU MU zU)
    (hMU_sp : Γ ⊢[PRAAx] spansSubspace U p N dU MU zU)
    (hMW_lt : Γ ⊢[PRAAx] lt MW (size p N dW))
    (hMW_ft : Γ ⊢[PRAAx] frameTest p N dW MW ≐ one)
    (hMW_sp : Γ ⊢[PRAAx] spansSubspace W p N dW MW zW)
    (hCW_lt : Γ ⊢[PRAAx] lt CW (size p N rW))
    (hCW_ft : Γ ⊢[PRAAx] frameTest p N rW CW ≐ one)
    (hCW_cols : Γ ⊢[PRAAx] colsInSubspace W p N rW CW zW)
    (hspW : Γ ⊢[PRAAx] dW ≐ d₀ + rW)
    (hMW_eq : Γ ⊢[PRAAx] MW ≐ horizontal p N d₀ B₀ CW)
    (hMall_lt : Γ ⊢[PRAAx] lt (horizontal p N dU MU CW) (size p N (dU + rW)))
    (hMall_ft : Γ ⊢[PRAAx] frameTest p N (dU + rW) (horizontal p N dU MU CW) ≐ one) :
    Γ ⊢[PRAAx] spansSubspace (sumInd U W) p N (dU + rW) (horizontal p N dU MU CW) (sumData p N zU zW) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  unfold spansSubspace
  ipra_enter [hv] with [hp, h1, hU, hW, hB₀_lt, hB₀_U, hMU_lt, hMU_ft, hMU_cols, hMU_sp,
    hMW_lt, hMW_ft, hMW_sp, hCW_lt, hCW_ft, hCW_cols, hspW, hMW_eq, hMall_lt, hMall_ft]
    using [subst_size, subst_inst2, subst_inFrameSpan, subst_horizontal, subst_sumData]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let zU' := Syn.shift zU
  let zW' := Syn.shift zW
  let d₀' := Syn.shift d₀
  let B₀' := Syn.shift B₀
  let dU' := Syn.shift dU
  let MU' := Syn.shift MU
  let dW' := Syn.shift dW
  let MW' := Syn.shift MW
  let CW' := Syn.shift CW
  let rW' := Syn.shift rW
  let Mall' := horizontal p' N' dU' MU' CW'
  let vv : PTm (n + 1) := var 0
  refine .andI (.impI ?_) (.impI ?_)
  · let ψ := neg (inst2 (sumInd U W) vv (sumData p' N' zU' zW') ≐ zero)
    have hS : ψ :: lt vv (size p' N' one) :: List.map Fm.shift Γ ⊢[PRAAx] ψ := Prf.hyp0
    have e := sumInd_elim (h1.wk (ψ := ψ)) (hv.wk (ψ := ψ)) hS
    have hinU := (spansSubspace_iff (hMU_sp.wk (ψ := ψ)) e.andE₁).mp e.andE₂.andE₂.andE₂.andE₁
    have hinW := (spansSubspace_iff (hMW_sp.wk (ψ := ψ)) e.andE₂.andE₁).mp e.andE₂.andE₂.andE₂.andE₂
    obtain ⟨cU, hcU, hmcU⟩ := (inFrameSpan_iff_coord (hp.andE₁.wk (ψ := ψ)) (hMU_lt.wk (ψ := ψ)) (hMU_ft.wk (ψ := ψ)) e.andE₁).mp hinU
    obtain ⟨cW, hcW, hmcW⟩ := (inFrameSpan_iff_coord (hp.andE₁.wk (ψ := ψ)) (hMW_lt.wk (ψ := ψ)) (hMW_ft.wk (ψ := ψ)) e.andE₂.andE₁).mp hinW
    let a0 := upperPart p' d₀' rW' one cW
    let bW := lowerPart p' d₀' rW' one cW
    have ha0 := upperPart_lt d₀' rW' one cW (h1.wk (ψ := ψ))
    have hw_split : _ ⊢[PRAAx] add p' N' one (mul p' N' d₀' one B₀' a0) (mul p' N' rW' one CW' bW) ≐ _ :=
      (mul_horizontal_vertical one CW' a0 bW (h1.wk (ψ := ψ)) (hspW.wk (ψ := ψ)) (hB₀_lt.wk (ψ := ψ))).eqSymm.eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' dW' one (hMW_eq.wk (ψ := ψ)).eqSymm
          (vertical_parts (h1.wk (ψ := ψ)) (hspW.wk (ψ := ψ)) hcW)).eqTrans hmcW)
    have hB₀a_U := subspace_mul_mem (hp.andE₁.wk (ψ := ψ)) (hU.wk (ψ := ψ)) (hB₀_lt.wk (ψ := ψ)) (hB₀_U.wk (ψ := ψ)) ha0
    let u_w := wit (sumWitBody U W) (size p' N' one) (sumWitData p' N' vv zU' zW')
    have hu_plus_lt := add_lt N' one u_w (mul p' N' d₀' one B₀' a0) (h1.wk (ψ := ψ))
    have hu_plus_U := isSubspace_add (hU.wk (ψ := ψ)) e.andE₁ e.andE₂.andE₂.andE₂.andE₁
      (mul_lt N' d₀' one B₀' a0 (h1.wk (ψ := ψ))) hB₀a_U
    have hinU' := (spansSubspace_iff (hMU_sp.wk (ψ := ψ)) hu_plus_lt).mp hu_plus_U
    obtain ⟨cU', _, hmcU'⟩ := (inFrameSpan_iff_coord (hp.andE₁.wk (ψ := ψ)) (hMU_lt.wk (ψ := ψ)) (hMU_ft.wk (ψ := ψ)) hu_plus_lt).mp hinU'
    have hMall_eq : _ ⊢[PRAAx] mul p' N' (dU' + rW') one Mall' (vertical p' dU' rW' one cU' bW) ≐ vv :=
      (mul_horizontal_vertical one CW' cU' bW (h1.wk (ψ := ψ)) (.eqRefl _) (hMU_lt.wk (ψ := ψ))).eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p' N' one hmcU' (.eqRefl _)).eqTrans
          ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_assoc N' one _ _ _ (h1.wk (ψ := ψ))).eqTrans
            ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p' N' one (.eqRefl _) hw_split).eqTrans e.andE₂.andE₂.andE₁)))
    exact (inFrameSpan_iff_coord (hp.andE₁.wk (ψ := ψ)) (hMall_lt.wk (ψ := ψ)) (hMall_ft.wk (ψ := ψ)) (hv.wk (ψ := ψ))).mpr
      ⟨vertical p' dU' rW' one cU' bW, vertical_lt one cU' bW (h1.wk (ψ := ψ)) (.eqRefl _), hMall_eq⟩
  · let ψ := inFrameSpan p' N' (dU' + rW') Mall' vv
    have hIF : ψ :: lt vv (size p' N' one) :: List.map Fm.shift Γ ⊢[PRAAx] ψ := Prf.hyp0
    obtain ⟨c, hc, hmc⟩ := (inFrameSpan_iff_coord (hp.andE₁.wk (ψ := ψ)) (hMall_lt.wk (ψ := ψ)) (hMall_ft.wk (ψ := ψ)) (hv.wk (ψ := ψ))).mp hIF
    let c₁ := upperPart p' dU' rW' one c
    let c₂ := lowerPart p' dU' rW' one c
    have hc₁ := upperPart_lt dU' rW' one c (h1.wk (ψ := ψ))
    have hc₂ := lowerPart_lt dU' rW' one c (h1.wk (ψ := ψ))
    have hsum := (mul_horizontal_vertical one CW' c₁ c₂ (h1.wk (ψ := ψ)) (.eqRefl _) (hMU_lt.wk (ψ := ψ))).eqSymm.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' (dU' + rW') one (.eqRefl _) (vertical_parts (h1.wk (ψ := ψ)) (.eqRefl _) hc)).eqTrans hmc)
    have hmem := sumInd_intro (h1.wk (ψ := ψ)) (mul_lt N' dU' one MU' c₁ (h1.wk (ψ := ψ)))
      (subspace_mul_mem (hp.andE₁.wk (ψ := ψ)) (hU.wk (ψ := ψ)) (hMU_lt.wk (ψ := ψ)) (hMU_cols.wk (ψ := ψ)) hc₁)
      (mul_lt N' rW' one CW' c₂ (h1.wk (ψ := ψ)))
      (subspace_mul_mem (hp.andE₁.wk (ψ := ψ)) (hW.wk (ψ := ψ)) (hCW_lt.wk (ψ := ψ)) (hCW_cols.wk (ψ := ψ)) hc₂)
    exact .impI (hmem.wk.impE ((congrInst2 (sumInd U W) hsum.wk (.eqRefl _)).eqTrans .hyp0))

/-- Grassmann dimension formula in `𝔽_p^N`:
`dim(U + W) + dim(U ∩ W) = dim(U) + dim(W)`. -/
theorem grassmann_dim_eq {U W : PTm 2} {p N zU zW : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] isSubspace U p N zU)
    (hW : Γ ⊢[PRAAx] isSubspace W p N zW) :
    Γ ⊢[PRAAx] subspaceDim (sumInd U W) p N (sumData p N zU zW) +
      subspaceDim (interInd U W) p N (pairT zU zW) ≐
      subspaceDim U p N zU + subspaceDim W p N zW := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hI := interInd_isSubspace hU hW
  have hS := sumInd_isSubspace h1 hU hW
  have bI := subspaceBasis_spec hp hI
  let d₀ := subspaceDim (interInd U W) p N (pairT zU zW)
  let B₀ := subspaceBasis (interInd U W) p N (pairT zU zW)
  have hB₀_lt := bI.andE₂.andE₁
  have hB₀_ft := bI.andE₂.andE₂.andE₁
  have hB₀_cols := bI.andE₂.andE₂.andE₂.andE₁
  have hB₀_sp := bI.andE₂.andE₂.andE₂.andE₂
  have hB₀_U := colsInSubspace_inter_left hB₀_cols
  have hB₀_W := colsInSubspace_inter_right hB₀_cols
  have rU := relativeComplement_spec hp hU hB₀_lt hB₀_ft hB₀_U
  have rW := relativeComplement_spec hp hW hB₀_lt hB₀_ft hB₀_W
  let dU_ext := extDim U p N d₀ B₀ zU
  let MU := extFrame U p N d₀ B₀ zU
  let dW_ext := extDim W p N d₀ B₀ zW
  let MW := extFrame W p N d₀ B₀ zW
  let CW := extComplement W p N d₀ B₀ zW
  let rW_dim := monus dW_ext d₀
  have hMU_lt : Γ ⊢[PRAAx] lt MU (size p N dU_ext) :=
    lt_congr rU.andE₂.andE₂.andE₂.andE₁.eqSymm (.eqRefl _)
      (horizontal_lt (eq_add_of_le rU.andE₁) hB₀_lt rU.andE₂.andE₂.andE₁)
  have hMU_ft := rU.andE₂.andE₂.andE₂.andE₂.andE₁
  have hMU_cols : Γ ⊢[PRAAx] colsInSubspace U p N dU_ext MU zU :=
    (extendFrameIn_spec hp hU hB₀_lt hB₀_ft hB₀_U).andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hMU_sp := rU.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hMW_lt : Γ ⊢[PRAAx] lt MW (size p N dW_ext) :=
    lt_congr rW.andE₂.andE₂.andE₂.andE₁.eqSymm (.eqRefl _)
      (horizontal_lt (eq_add_of_le rW.andE₁) hB₀_lt rW.andE₂.andE₂.andE₁)
  have hMW_ft := rW.andE₂.andE₂.andE₂.andE₂.andE₁
  have hMW_sp := rW.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hCW_lt := rW.andE₂.andE₂.andE₁
  have hCW_ft := rW.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hCW_cols := rW.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hdisj_W := rW.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hdisj_UW := disjoint_extend_complement hp hW hB₀_sp hMU_sp hCW_lt hCW_ft hCW_cols hdisj_W
  let M_all := horizontal p N dU_ext MU CW
  have hMall_lt := horizontal_lt (.eqRefl (dU_ext + rW_dim)) hMU_lt hCW_lt
  have hMall_ft := directSum_frame_of_disjoint hp hMU_lt hMU_ft hCW_lt hCW_ft hdisj_UW
  have hMall_sp := spansSubspace_directSum hp hU hW hB₀_lt hB₀_U
    hMU_lt hMU_ft hMU_cols hMU_sp hMW_lt hMW_ft hMW_sp hCW_lt hCW_ft hCW_cols
    (eq_add_of_le rW.andE₁) rW.andE₂.andE₂.andE₂.andE₁ hMall_lt hMall_ft
  have bU := subspaceBasis_spec hp hU
  have bW := subspaceBasis_spec hp hW
  have bS := subspaceBasis_spec hp hS
  have hdU_eq := frame_dim_eq_of_spansSubspace hp.andE₁
    hMU_lt hMU_ft hMU_sp bU.andE₂.andE₁ bU.andE₂.andE₂.andE₁ bU.andE₂.andE₂.andE₂.andE₂
  have hdW_eq := frame_dim_eq_of_spansSubspace hp.andE₁
    hMW_lt hMW_ft hMW_sp bW.andE₂.andE₁ bW.andE₂.andE₂.andE₁ bW.andE₂.andE₂.andE₂.andE₂
  have hdS_eq := frame_dim_eq_of_spansSubspace hp.andE₁
    bS.andE₂.andE₁ bS.andE₂.andE₂.andE₁ bS.andE₂.andE₂.andE₂.andE₂
    hMall_lt hMall_ft hMall_sp
  exact (congrAdd hdS_eq (.eqRefl d₀)).eqTrans
    ((add_assoc dU_ext rW_dim d₀).eqTrans
      ((congrAdd (.eqRefl dU_ext) ((add_comm rW_dim d₀).eqTrans (eq_add_of_le rW.andE₁).eqSymm)).eqTrans
        (congrAdd hdU_eq hdW_eq)))

private theorem spansSubspace_inter_nested {F₀ F₁ G₀ G₁ : PTm 2} {p N d B zF₀ zF₁ zG₀ zG₁ : PTm n}
    (hsubF : Γ ⊢[PRAAx] subOf F₀ F₁ p N zF₀ zF₁)
    (hsubG : Γ ⊢[PRAAx] subOf G₀ G₁ p N zG₀ zG₁)
    (hsp : Γ ⊢[PRAAx] spansSubspace (interInd (interInd F₀ G₁) (interInd F₁ G₀)) p N d B
      (pairT (pairT zF₀ zG₁) (pairT zF₁ zG₀))) :
    Γ ⊢[PRAAx] spansSubspace (interInd F₀ G₀) p N d B (pairT zF₀ zG₀) := by
  unfold spansSubspace
  ipra_enter [hv] with [hsubF, hsubG, hsp]
    using [subst_size, subst_inst2, subst_inFrameSpan, subst_pairT]
  let p' := Syn.shift p
  let N' := Syn.shift N
  let d' := Syn.shift d
  let B' := Syn.shift B
  let vv : PTm (n + 1) := var 0
  let zF₀' := Syn.shift zF₀
  let zF₁' := Syn.shift zF₁
  let zG₀' := Syn.shift zG₀
  let zG₁' := Syn.shift zG₁
  let z₀₁' := pairT zF₀' zG₁'
  let z₁₀' := pairT zF₁' zG₀'
  refine .andI (.impI ?_) (.impI ?_)
  · let ψ := neg (inst2 (interInd F₀ G₀) vv (pairT zF₀' zG₀') ≐ zero)
    have hψ : ψ :: lt vv (size p' N' one) :: List.map Fm.shift Γ ⊢[PRAAx] ψ := Prf.hyp0
    have p0 := (interInd_ne_zero_iff F₀ G₀ vv zF₀' zG₀').mp hψ
    have p1 := (interInd_ne_zero_iff F₀ G₁ vv zF₀' zG₁').mpr
      (.andI p0.andE₁ (subOf_at (hsubG.wk (ψ := ψ)) (hv.wk (ψ := ψ)) p0.andE₂))
    have p2 := (interInd_ne_zero_iff F₁ G₀ vv zF₁' zG₀').mpr
      (.andI (subOf_at (hsubF.wk (ψ := ψ)) (hv.wk (ψ := ψ)) p0.andE₁) p0.andE₂)
    exact (spansSubspace_iff (hsp.wk (ψ := ψ)) (hv.wk (ψ := ψ))).mp
      ((interInd_ne_zero_iff (interInd F₀ G₁) (interInd F₁ G₀) vv z₀₁' z₁₀').mpr (.andI p1 p2))
  · let ψ := inFrameSpan p' N' d' B' vv
    have hmem := (spansSubspace_iff (hsp.wk (ψ := ψ)) (hv.wk (ψ := ψ))).mpr Prf.hyp0
    have pair := (interInd_ne_zero_iff (interInd F₀ G₁) (interInd F₁ G₀) vv z₀₁' z₁₀').mp hmem
    exact (interInd_ne_zero_iff F₀ G₀ vv zF₀' zG₀').mpr
      (.andI ((interInd_ne_zero_iff F₀ G₁ vv zF₀' zG₁').mp pair.andE₁).andE₁
             ((interInd_ne_zero_iff F₁ G₀ vv zF₁' zG₀').mp pair.andE₂).andE₂)

private theorem subOf_sum_nested {F₀ F₁ G₀ G₁ : PTm 2} {p N zF₀ zF₁ zG₀ zG₁ : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hI₁₁ : Γ ⊢[PRAAx] isSubspace (interInd F₁ G₁) p N (pairT zF₁ zG₁))
    (hsubF : Γ ⊢[PRAAx] subOf F₀ F₁ p N zF₀ zF₁)
    (hsubG : Γ ⊢[PRAAx] subOf G₀ G₁ p N zG₀ zG₁) :
    Γ ⊢[PRAAx] subOf (sumInd (interInd F₀ G₁) (interInd F₁ G₀)) (interInd F₁ G₁) p N
      (sumData p N (pairT zF₀ zG₁) (pairT zF₁ zG₀)) (pairT zF₁ zG₁) := by
  unfold subOf
  ipra_enter [hv, hmemB] with [h1, hI₁₁, hsubF, hsubG]
    using [subst_size, subst_inst2, subst_sumData, subst_pairT]
  have e := sumInd_elim h1 hv hmemB
  have p1 := (interInd_ne_zero_iff F₀ G₁ _ (Syn.shift zF₀) (Syn.shift zG₁)).mp e.andE₂.andE₂.andE₂.andE₁
  have p2 := (interInd_ne_zero_iff F₁ G₀ _ (Syn.shift zF₁) (Syn.shift zG₀)).mp e.andE₂.andE₂.andE₂.andE₂
  have h1_I₁₁ := (interInd_ne_zero_iff F₁ G₁ _ (Syn.shift zF₁) (Syn.shift zG₁)).mpr
    (.andI (subOf_at hsubF e.andE₁ p1.andE₁) p1.andE₂)
  have h2_I₁₁ := (interInd_ne_zero_iff F₁ G₁ _ (Syn.shift zF₁) (Syn.shift zG₁)).mpr
    (.andI p2.andE₁ (subOf_at hsubG e.andE₂.andE₁ p2.andE₂))
  have hsum := isSubspace_add hI₁₁ e.andE₁ h1_I₁₁ e.andE₂.andE₁ h2_I₁₁
  exact .impI (hsum.wk.impE ((congrInst2 (interInd F₁ G₁) e.andE₂.andE₂.andE₁.wk (.eqRefl _)).eqTrans .hyp0))

/-- Concrete 2D two-flag cell complement and inclusion-exclusion dimension identity:
for nested subspaces `F₀ ⊆ F₁` and `G₀ ⊆ G₁` of `𝔽_p^N`, extending a basis of
`B = (F₀ ∩ G₁) + (F₁ ∩ G₀)` inside `F₁ ∩ G₁` yields a cell complement `V` of width
`a` satisfying `a + dim(F₀ ∩ G₁) + dim(F₁ ∩ G₀) = dim(F₁ ∩ G₁) + dim(F₀ ∩ G₀)`. -/
theorem twoFlag_cell_dim_eq {F₀ F₁ G₀ G₁ : PTm 2} {p N zF₀ zF₁ zG₀ zG₁ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hF₀ : Γ ⊢[PRAAx] isSubspace F₀ p N zF₀)
    (hF₁ : Γ ⊢[PRAAx] isSubspace F₁ p N zF₁)
    (hG₀ : Γ ⊢[PRAAx] isSubspace G₀ p N zG₀)
    (hG₁ : Γ ⊢[PRAAx] isSubspace G₁ p N zG₁)
    (hsubF : Γ ⊢[PRAAx] subOf F₀ F₁ p N zF₀ zF₁)
    (hsubG : Γ ⊢[PRAAx] subOf G₀ G₁ p N zG₀ zG₁) :
    let I₀₀ := interInd F₀ G₀
    let I₀₁ := interInd F₀ G₁
    let I₁₀ := interInd F₁ G₀
    let I₁₁ := interInd F₁ G₁
    let z₀₀ := pairT zF₀ zG₀
    let z₀₁ := pairT zF₀ zG₁
    let z₁₀ := pairT zF₁ zG₀
    let z₁₁ := pairT zF₁ zG₁
    let B := sumInd I₀₁ I₁₀
    let zB := sumData p N z₀₁ z₁₀
    let a := monus (subspaceDim I₁₁ p N z₁₁) (subspaceDim B p N zB)
    Γ ⊢[PRAAx] le (subspaceDim B p N zB) (subspaceDim I₁₁ p N z₁₁) ⋏
      (a + subspaceDim I₀₁ p N z₀₁ + subspaceDim I₁₀ p N z₁₀ ≐
        subspaceDim I₁₁ p N z₁₁ + subspaceDim I₀₀ p N z₀₀) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  let I₀₀ := interInd F₀ G₀
  let I₀₁ := interInd F₀ G₁
  let I₁₀ := interInd F₁ G₀
  let I₁₁ := interInd F₁ G₁
  let z₀₀ := pairT zF₀ zG₀
  let z₀₁ := pairT zF₀ zG₁
  let z₁₀ := pairT zF₁ zG₀
  let z₁₁ := pairT zF₁ zG₁
  let B := sumInd I₀₁ I₁₀
  let zB := sumData p N z₀₁ z₁₀
  have hI₀₀ := interInd_isSubspace hF₀ hG₀
  have hI₀₁ := interInd_isSubspace hF₀ hG₁
  have hI₁₀ := interInd_isSubspace hF₁ hG₀
  have hI₁₁ := interInd_isSubspace hF₁ hG₁
  have hB := sumInd_isSubspace h1 hI₀₁ hI₁₀
  have hgr := grassmann_dim_eq hp hI₀₁ hI₁₀
  have b1 := subspaceBasis_spec hp (interInd_isSubspace hI₀₁ hI₁₀)
  have b2 := subspaceBasis_spec hp hI₀₀
  have hsp1_on_I₀₀ := spansSubspace_inter_nested hsubF hsubG b1.andE₂.andE₂.andE₂.andE₂
  have hI_eq := frame_dim_eq_of_spansSubspace hp.andE₁
    b1.andE₂.andE₁ b1.andE₂.andE₂.andE₁ hsp1_on_I₀₀
    b2.andE₂.andE₁ b2.andE₂.andE₂.andE₁ b2.andE₂.andE₂.andE₂.andE₂
  have hB_dim : Γ ⊢[PRAAx] subspaceDim B p N zB + subspaceDim I₀₀ p N z₀₀ ≐
      subspaceDim I₀₁ p N z₀₁ + subspaceDim I₁₀ p N z₁₀ :=
    (congrAdd (.eqRefl _) hI_eq.eqSymm).eqTrans hgr
  have hsubB := subOf_sum_nested h1 hI₁₁ hsubF hsubG
  have hle := subspace_dim_le_of_subset hp hB hI₁₁ hsubB
  let a := monus (subspaceDim I₁₁ p N z₁₁) (subspaceDim B p N zB)
  have hadd : Γ ⊢[PRAAx] a + subspaceDim I₀₁ p N z₀₁ + subspaceDim I₁₀ p N z₁₀ ≐
      subspaceDim I₁₁ p N z₁₁ + subspaceDim I₀₀ p N z₀₀ :=
    (add_assoc a _ _).eqTrans
      ((congrAdd (.eqRefl a) hB_dim.eqSymm).eqTrans
        ((add_assoc a _ _).eqSymm.eqTrans
          (congrAdd ((add_comm a _).eqTrans (eq_add_of_le hle).eqSymm) (.eqRefl _))))
  exact .andI hle hadd

#print axioms colVec_lt
#print axioms colVec_horizontal_left
#print axioms colVec_horizontal_new
#print axioms colVec_horizontal_right
#print axioms colVec_one_zero
#print axioms isSubspace_zero
#print axioms isSubspace_add
#print axioms spansSubspace_iff
#print axioms subOf_at
#print axioms colsInSubspace_at
#print axioms colsInSubspace_zero
#print axioms colsInSubspace_horizontal
#print axioms pivotRow_spec
#print axioms coordRow_lt
#print axioms dualRow_mul_eq_unit
#print axioms steinitz_extend
#print axioms frameTest_zero
#print axioms frame_of_trivial_kernel
#print axioms inFrameSpan_iff_coord
#print axioms subspace_mul_scalar
#print axioms subspace_neg_mem
#print axioms subspace_mul_mem
#print axioms extendFrameIn_spec
#print axioms subspaceBasis_spec
#print axioms relativeComplement_spec
#print axioms subspace_card_eq_pw
#print axioms frame_dim_unique
#print axioms frame_dim_eq_of_spansSubspace
#print axioms subspace_dim_le_of_subset
#print axioms subspace_eq_of_subset_dim_eq
#print axioms basisChange_of_full_frame
#print axioms spanInd_isSubspace
#print axioms interInd_ne_zero_iff
#print axioms interInd_isSubspace
#print axioms sumInd_intro
#print axioms sumInd_elim
#print axioms sumInd_isSubspace
#print axioms subspace_modular_law
#print axioms directSum_frame_of_disjoint
#print axioms grassmann_dim_eq
#print axioms twoFlag_cell_dim_eq

end LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
