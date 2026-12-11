import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticShellTail
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum

/-!
# Finite Gaussian summation by parts with explicit error

A bound on all live character prefixes and a descending natural
profile for the sampled weight differences control the Abel sum.
The same theorem applies to any finite Gaussian rational sequence
whose complete sum vanishes.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianAbelVariation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticAbel (productBody dropBody drop_at finite_abel_eq)
open ComplexQuarticShellTail (monotoneDropRows subst_monotoneDropRows monotone_drop_row_at sum_bound_of_monotone_drops)
open GaussianRationalFiniteSum (sum sum_canonical subst_sum)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded qsub subst_bounded subst_qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixRadius (c : PTm 2) (N x R E : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    bounded (sum c (succ (var 0)) (Syn.shift x)) (Syn.shift R) (Syn.shift E))

ipra_subst prefixRadius [Syn.subst_shift, Syn.shift_subst]

def weightDifference (g : PTm 2) : PTm 2 :=
  qsub g (inst2 g (succ (var 0)) (var 1))

theorem weight_at (g : PTm 2) (i x : PTm n) :
    inst2 (weightDifference g) i x = qsub (inst2 g i x) (inst2 g (succ i) x) := by
  change Syn.subst ![i,x] (weightDifference g) = _
  simp only [weightDifference, subst_qsub, subst_inst2, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem prefix_at (c : PTm 2) (N x R E i : PTm n)
    (h : Γ ⊢[PRAAx] prefixRadius c N x R E) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (sum c (succ i) x) R E := by
  have rule : Γ ⊢[PRAAx] lt i N ⟶ bounded (sum c (succ i) x) R E := by
    have b := h.allE i
    simpa only [prefixRadius, Fm.subst_imp, subst_lt, subst_sum, subst_bounded,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using b
  exact .impE rule hi

/-- The variation term of finite Abel summation inherits the prefix
radius and the telescoping budget of the weight differences. -/
theorem monotone_variation_bound (c g v : PTm 2) (N x y R E P C D : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hPrefix : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (hDrops : Γ ⊢[PRAAx] monotoneDropRows (weightDifference g) v N x y P C D) :
    Γ ⊢[PRAAx] bounded (sum (dropBody c g) N x)
      (R*P*monus (inst2 v zero y) (inst2 v N y)+N*(R*C)) (E*D) := by
  have hRows : Γ ⊢[PRAAx] monotoneDropRows (dropBody c g) v N x y (R*P) (R*C) (E*D) := by
    ipra_enter [hi]
    let Δ := Γ.map Fm.shift
    let sh (a : PTm n) := Syn.shift a
    let i : PTm (n+1) := var 0
    let Δi := lt i (sh N) :: Δ
    have hs : Δ ⊢[PRAAx] prefixRadius c (sh N) (sh x) (sh R) (sh E) := by
      simpa only [Δ,sh,Fm.shift,subst_prefixRadius,Syn.shift] using hPrefix.shift
    have hw : Δ ⊢[PRAAx] monotoneDropRows (weightDifference g) v
        (sh N) (sh x) (sh y) (sh P) (sh C) (sh D) := by
      simpa only [Δ,sh,Fm.shift,subst_monotoneDropRows,Syn.shift,one,
        ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hDrops.shift
    have hg := monotone_drop_row_at (weightDifference g) v _ _ _ _ _ _ i hw.wk hi
    have hc := prefix_at c _ _ _ _ i hs.wk hi
    have denE : Δi ⊢[PRAAx] le one (sh E) := (Order.shift_one_le hE).wk
    have denD : Δi ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk
    have prod : Δi ⊢[PRAAx] bounded (inst2 (dropBody c g) i (sh x))
        (sh R*sh P*monus (inst2 v i (sh y)) (inst2 v (succ i) (sh y))+sh R*sh C) (sh E*sh D) := by
      rw [drop_at, ← weight_at g]
      exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
        (bounded_product _ _ _ _ _ _ denE denD hc hg.andE₂.andE₂)
    simpa [Δi,Δ,sh,Syn.shift,i,LeanProofs.IPRA.PTm.subst_mul] using
      (Prf.andI hg.andE₁ (Prf.andI hg.andE₂.andE₁ prod))
  exact sum_bound_of_monotone_drops (dropBody c g) v N x y (R*P) (R*C) (E*D)
    (positive_product _ _ hE hD) hRows

/-- The weighted sum includes the terminal term when the full
unweighted sum is only bounded. -/
theorem bounded_terminal_scaled_bound (c g v : PTm 2) (N x y R E P C D A : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hTerminal : Γ ⊢[PRAAx] bounded (sum c N x) R E)
    (hWeight : Γ ⊢[PRAAx] bounded (inst2 g N x) A D)
    (hPrefix : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (hDrops : Γ ⊢[PRAAx] monotoneDropRows (weightDifference g) v N x y P C D) :
    Γ ⊢[PRAAx] bounded (sum (productBody c g) N x)
      (R*A+(R*P*monus (inst2 v zero y) (inst2 v N y)+N*(R*C))) (E*D) := by
  have terminal := bounded_product _ _ _ _ _ _ hE hD hTerminal hWeight
  have variation := monotone_variation_bound c g v N x y R E P C D hE hD hPrefix hDrops
  exact bound_congr (finite_abel_eq c g x N).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalHornerPerturbation.bounded_sum_same_den _ _ _ _ _
      (positive_product _ _ hE hD) terminal variation)

/-- The weighted finite sum simplifies when its unweighted boundary
term vanishes and the weight differences have a summable budget. -/
theorem zero_boundary_scaled_bound (c g v : PTm 2) (N x y R E P C D : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hzero : Γ ⊢[PRAAx] sum c N x ≐ qzero)
    (hPrefix : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (hDrops : Γ ⊢[PRAAx] monotoneDropRows (weightDifference g) v N x y P C D) :
    Γ ⊢[PRAAx] bounded (sum (productBody c g) N x)
      (R*P*monus (inst2 v zero y) (inst2 v N y)+N*(R*C)) (E*D) := by
  have hb := monotone_variation_bound c g v N x y R E P C D hE hD hPrefix hDrops
  have he := (finite_abel_eq c g x N).eqTrans
    ((qadd_congr ((qmul_congr hzero (.eqRefl _)).eqTrans (qmul_zero_left _)) (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _)))
  exact bound_congr he.eqSymm (.eqRefl _) (.eqRefl _) hb

/-- Unit-slope specialization of the Abel bound. -/
theorem zero_boundary_bound (c g v : PTm 2) (N x y R E C D : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hzero : Γ ⊢[PRAAx] sum c N x ≐ qzero)
    (hPrefix : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (hDrops : Γ ⊢[PRAAx] monotoneDropRows (weightDifference g) v N x y one C D) :
    Γ ⊢[PRAAx] bounded (sum (productBody c g) N x)
      (R*monus (inst2 v zero y) (inst2 v N y)+N*(R*C)) (E*D) :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (zero_boundary_scaled_bound c g v N x y R E one C D hE hD hzero hPrefix hDrops)

open GaussianPositiveRadiusFiniteSum
  (boundBy rowBounds subst_boundBy subst_rowBounds row_at from_embedded_representation multiply_bound)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul)
open RationalCubeMidpoint (fraction fraction_represents subst_fraction)
open RationalGaussianEmbedding (embed subst_embed)

/-- The variation term in finite summation by parts is bounded by the
sum of its positive row radii times the prefix bound. This also
applies when a terminal boundary term remains. -/
theorem positive_variation_bound (c g d : PTm 2) (N x y R E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (hPrefix : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (hDrops : Γ ⊢[PRAAx] rowBounds (weightDifference g) d N x y) :
    Γ ⊢[PRAAx] boundBy (sum (dropBody c g) N x) (qmul (embed (fraction R E)) (sum d N y)) := by
  let r := embed (fraction R E)
  have rows : Γ ⊢[PRAAx] rowBounds (dropBody c g) (multiplyBody d) N x (pairT r y) := by
    ipra_enter [hi]
    let Δ := Γ.map Fm.shift
    let sh (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δi := lt i (sh N) :: Δ
    have hs : Δ ⊢[PRAAx] prefixRadius c (sh N) (sh x) (sh R) (sh E) := by
      simpa only [Δ,sh,Fm.shift,subst_prefixRadius,Syn.shift] using hPrefix.shift
    have hw : Δ ⊢[PRAAx] rowBounds (weightDifference g) d (sh N) (sh x) (sh y) := by
      simpa only [Δ,sh,Fm.shift,subst_rowBounds,Syn.shift] using hDrops.shift
    have den : Δi ⊢[PRAAx] le one (sh E) := (Order.shift_one_le hE).wk
    have hc := prefix_at c _ _ _ _ i hs.wk hi
    have hg := row_at (weightDifference g) d _ _ _ i hw.wk hi
    have radius : sh r = embed (fraction (sh R) (sh E)) := by
      simp only [sh,r,Syn.shift,subst_embed,subst_fraction]
    have pc : Δi ⊢[PRAAx] boundBy (sum c (succ i) (sh x)) (sh r) := by
      rw [radius]
      exact from_embedded_representation _ _ _ _ den (fraction_represents _ _ den) hc
    have hb : Δi ⊢[PRAAx] boundBy (inst2 (dropBody c g) i (sh x))
        (qmul (sh r) (inst2 d i (sh y))) := by
      rw [drop_at, ← weight_at g]
      exact multiply_bound _ _ _ _ pc hg
    have out := GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _)
      (multiply_body_at d (sh r) i (sh y)).eqSymm hb
    simpa [Δi,Δ,sh,i,Syn.shift,subst_pairT] using out
  have hb := GaussianPositiveRadiusFiniteSum.sum_bound _ _ _ _ _ rows
  exact GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) (sum_multiply d r N y) hb

/-- Summation by parts with positive rational radii on individual rows.
The finite sum of those radii pays the variation on the whole interval. -/
theorem zero_boundary_positive_bound (c g d : PTm 2) (N x y R E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (hzero : Γ ⊢[PRAAx] sum c N x ≐ qzero)
    (hPrefix : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (hDrops : Γ ⊢[PRAAx] rowBounds (weightDifference g) d N x y) :
    Γ ⊢[PRAAx] boundBy (sum (productBody c g) N x) (qmul (embed (fraction R E)) (sum d N y)) := by
  have he := (finite_abel_eq c g x N).eqTrans
    ((qadd_congr ((qmul_congr hzero (.eqRefl _)).eqTrans (qmul_zero_left _)) (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _)))
  exact GaussianPositiveRadiusFiniteSum.bound_congr he.eqSymm (.eqRefl _)
    (positive_variation_bound c g d N x y R E hE hPrefix hDrops)

section

open GaussianCoefficientNameBounds (unit unit_positive subst_unit)

/-- Cleared root-drop coefficient on a geometric phase band. -/
def bandScale (p B t : PTm n) : PTm n := num 3*(unit t*B*unit p)
/-- Phase variation allowance per step on a geometric phase band. -/
def bandAllowance (K p R B : PTm n) : PTm n := unit K*(num 3*R*unit p+two*B)
/-- Common positive denominator for a geometric phase band. -/
def bandDen (K p B t : PTm n) : PTm n := unit K*(unit t*B*unit p)

ipra_subst bandScale [subst_unit]
ipra_subst bandAllowance [subst_unit]
ipra_subst bandDen [subst_unit]

theorem bandDen_positive (K p B t : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (bandDen K p B t) :=
  positive_product _ _ (unit_positive K)
    (positive_product _ _ (positive_product _ _ (unit_positive t) hB) (unit_positive p))

/-- Any weighted-phase body evaluated at consecutive indices starting at
`start` satisfies the geometric band monotone drop-row bound. -/
theorem weighted_phase_drop_row (g : PTm 2) (x start i K p a b tpos tneg den R d t B : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hB : Γ ⊢[PRAAx] le one B) (hBs : Γ ⊢[PRAAx] le B start)
    (hw : Γ ⊢[PRAAx] inst2 g i x ≐
      ComplexQuarticVariation.weightedPhase K p a b tpos tneg den (succ (start+i)))
    (hw' : Γ ⊢[PRAAx] inst2 g (succ i) x ≐
      ComplexQuarticVariation.weightedPhase K p a b tpos tneg den (succ (start+succ i))) :
    let y := ComplexQuarticShellTail.rootData start K a b
    let v := offB rwG
    Γ ⊢[PRAAx] le (inst2 v (succ i) y) (inst2 v i y) ⋏ (le (inst2 v i y) (inst2 v zero y) ⋏
      bounded (inst2 (weightDifference g) i x)
        (bandScale p B t*monus (inst2 v i y) (inst2 v (succ i) y)+bandAllowance K p R B)
        (bandDen K p B t)) := by
  dsimp only
  let N := succ (start+i)
  have first : Γ ⊢[PRAAx] le (succ start) N := Order.succ_le_succ (le_add_right start i)
  have hN := le_trans (le_succ_self _) first
  have e := ComplexQuarticShellTail.root_at (Γ := Γ) start i K a b
  have e' := ComplexQuarticShellTail.next_root_at (Γ := Γ) start i K a b
  have e0 := ComplexQuarticShellTail.root_at_zero (Γ := Γ) start K a b
  refine .andI (le_congr e'.eqSymm e.eqSymm (rw_anti K a b (le_succ_self N)))
    (.andI (le_congr e.eqSymm e0.eqSymm (rw_anti K a b first)) ?_)
  have gap := ComplexQuarticVariation.weighted_phase_geometric_shell_unit_at K p a b tpos tneg den N R d t B
    (.andI (Common.one_le_succ _) hd) hR (le_trans hRs hN) hb hab (le_trans ht hN) hB (le_trans hBs hN)
  have w' : Γ ⊢[PRAAx] inst2 g (succ i) x ≐
      ComplexQuarticVariation.weightedPhase K p a b tpos tneg den (succ N) :=
    hw'.eqTrans (by
      ipra_congr (ComplexQuarticVariation.weightedPhase (var 0) (var 1) (var 2) (var 3)
        (var 4) (var 5) (var 6) (var 7) : PTm 8)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,congrSucc (add_succ start i)])
  rw [weight_at]
  refine bound_congr (GaussianRationalSyntheticDivision.qsub_congr hw.eqSymm w'.eqSymm) ?_ (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (bandDen_positive K p B t hB) gap)
  refine (show Γ ⊢[PRAAx] num 3*monus (rootWeight K a b N) (rootWeight K a b (succ N))*
      (unit t*B*unit p)+bandAllowance K p R B ≐
      bandScale p B t*monus (rootWeight K a b N) (rootWeight K a b (succ N))+bandAllowance K p R B by
    unfold bandScale; ipra_ring).eqTrans ?_
  exact congrAdd (congrMul (.eqRefl _) (congrMonus e.eqSymm e'.eqSymm)) (.eqRefl _)

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianAbelVariation
