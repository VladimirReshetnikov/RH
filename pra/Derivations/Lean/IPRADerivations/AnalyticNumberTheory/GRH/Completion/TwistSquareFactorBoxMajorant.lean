import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareFactorBoxSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarePairReindex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalAxisMajorant
import IPRADerivations.Core.BinderTactics

/-!
# Finite majorant for the square-odd-part pair sum

Termwise majorization on the reindexed box reduces to bounds for the
two-term scale sum and a single reciprocal prefix.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareFactorBoxMajorant

open_ipra
open LeanProofs.IPRA.Analysis
open TwistSquareFactorBoxSum (productData productBody product_at scale_triple_sum)
open TwistSquarePairBox (boxSize subst_boxSize)
open TwistSquarePairIndex (backward pairSize subst_backward subst_pairSize)
open TwistSquarePairReindex (squareRows boxRows box_empty square_reindex_sum)
open GaussianRationalAxisMajorant (dominates dominates_congr rows sum_bound zero_dominated)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPositiveRealArithmetic (positive positiveTerms positive_term positive_multiply positive_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productRows (scaleWeight factor : PTm 2) : PTm 2 :=
  productBody (productBody (productBody scaleWeight factor) factor) factor

def boxData (B s x : PTm n) : PTm n := productData B (productData B (productData B s x) x) x
ipra_subst boxData [TwistSquareFactorBoxSum.subst_productData]

theorem product_row_at (scaleWeight factor : PTm 2) (B s x j : PTm n) :
    let q := quo j B
    let r := quo q B
    let scale := inst2 scaleWeight (quo r B) s
    let g := inst2 factor (rem r B) x
    let u := inst2 factor (rem q B) x
    let v := inst2 factor (rem j B) x
    Γ ⊢[PRAAx] inst2 (productRows scaleWeight factor) j (boxData B s x) ≐
      qmul (qmul (qmul scale g) u) v := by
  intro q r scale g u v
  let base := productData B s x
  let next := productData B base x
  have first := product_at (Γ := Γ) scaleWeight factor B s x r
  have second := product_at (Γ := Γ) (productBody scaleWeight factor) factor B base x q
  have third := product_at (Γ := Γ) (productBody (productBody scaleWeight factor) factor) factor B next x j
  exact third.eqTrans (qmul_congr (second.eqTrans (qmul_congr first (.eqRefl u))) (.eqRefl v))

theorem product_row_indices (N j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j (boxSize N)) :
    let B := two*N
    let q := quo j B
    let r := quo q B
    Γ ⊢[PRAAx] lt (quo r B) two ⋏ (lt (rem r B) B ⋏ (lt (rem q B) B ⋏ lt (rem j B) B)) := by
  intro B q r
  have hB := Common.pos_of_one_le (Common.one_le_two_mul N hN)
  have ltq : Γ ⊢[PRAAx] lt q ((two*B)*B) :=
    Division.quo_lt_of_lt_mul hB (lt_congr (.eqRefl _) (mul_comm ((two*B)*B) B) hj)
  have ltr : Γ ⊢[PRAAx] lt r (two*B) :=
    Division.quo_lt_of_lt_mul hB (lt_congr (.eqRefl _) (mul_comm (two*B) B) ltq)
  have lts : Γ ⊢[PRAAx] lt (quo r B) two :=
    Division.quo_lt_of_lt_mul hB (lt_congr (.eqRefl _) (mul_comm two B) ltr)
  exact .andI lts (.andI (div_mod_at (x := r) hB).andE₂
    (.andI (div_mod_at (x := q) hB).andE₂ (div_mod_at (x := j) hB).andE₂))

private theorem product_positive (scaleWeight factor : PTm 2) (N s x j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j (boxSize N))
    (scale : Γ ⊢[PRAAx] positiveTerms scaleWeight two s)
    (factorRows : Γ ⊢[PRAAx] positiveTerms factor (two*N) x) :
    Γ ⊢[PRAAx] positive (inst2 (productRows scaleWeight factor) j (boxData (two*N) s x)) := by
  let B := two*N
  have h := product_row_indices N j hN hj
  have hS := positive_term scaleWeight two s _ scale h.andE₁
  have hg := positive_term factor B x _ factorRows h.andE₂.andE₁
  have hu := positive_term factor B x _ factorRows h.andE₂.andE₂.andE₁
  have hv := positive_term factor B x _ factorRows h.andE₂.andE₂.andE₂
  exact positive_congr (product_row_at scaleWeight factor B s x j).eqSymm
    (positive_multiply _ _ (positive_multiply _ _ (positive_multiply _ _ hS hg) hu) hv)

def occupiedRows (f scaleWeight factor : PTm 2) (N y s x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (boxSize (Syn.shift N)) ⟶
    lt (backward (Syn.shift N) (var 0)) (pairSize (Syn.shift N)) ⟶
      dominates (inst2 (boxRows f) (var 0) (pairT (Syn.shift N) (Syn.shift y)))
        (inst2 (productRows scaleWeight factor) (var 0) (boxData (two*Syn.shift N) (Syn.shift s) (Syn.shift x))))
ipra_subst occupiedRows [Syn.subst_shift, Syn.shift_subst]

private theorem occupied_at (f scaleWeight factor : PTm 2) (N y s x j : PTm n)
    (h : Γ ⊢[PRAAx] occupiedRows f scaleWeight factor N y s x)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N)) (inside : Γ ⊢[PRAAx] lt (backward N j) (pairSize N)) :
    Γ ⊢[PRAAx] dominates (inst2 (boxRows f) j (pairT N y))
      (inst2 (productRows scaleWeight factor) j (boxData (two*N) s x)) := by
  refine .impE (.impE ?_ hj) inside
  simpa [occupiedRows] using h.allE j

/-- Unoccupied addresses contribute zero and are bounded by the same positive product weight. -/
theorem box_rows_dominated (f scaleWeight factor : PTm 2) (N y s x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (scale : Γ ⊢[PRAAx] positiveTerms scaleWeight two s)
    (factorRows : Γ ⊢[PRAAx] positiveTerms factor (two*N) x)
    (occupied : Γ ⊢[PRAAx] occupiedRows f scaleWeight factor N y s x) :
    Γ ⊢[PRAAx] rows (boxRows f) (productRows scaleWeight factor) (boxSize N)
      (pairT N y) (boxData (two*N) s x) := by
  ipra_enter [hj] with [hN, scale, factorRows, occupied]
    using [subst_boxSize, subst_boxData, subst_occupiedRows]
  let B := Syn.shift N
  let Y := Syn.shift y
  let S := Syn.shift s
  let X := Syn.shift x
  let j : PTm (n+1) := var 0
  ipra_cases (lt_or_le (backward B j) (pairSize B)) as [inside, outside]
    with [hN, scale, factorRows, occupied, hj]
  · exact occupied_at f scaleWeight factor B Y S X j occupied hj inside
  · have h := product_positive scaleWeight factor B S X j hN hj scale factorRows
    exact dominates_congr (box_empty f B Y j outside).eqSymm (.eqRefl _) (zero_dominated _ h)

theorem box_bound (scaleWeight factor : PTm 2) (B s x C E A D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (scale : Γ ⊢[PRAAx] bounded (sum scaleWeight two s) C E)
    (factorBound : Γ ⊢[PRAAx] bounded (sum factor B x) A D) :
    Γ ⊢[PRAAx] bounded (sum (productRows scaleWeight factor) (((two*B)*B)*B) (boxData B s x))
      (((C*A)*A)*A) (((E*D)*D)*D) := by
  let S := sum scaleWeight two s
  let F := sum factor B x
  have d₁ := positive_product E D hE hD
  have d₂ := positive_product (E*D) D d₁ hD
  have step₁ := bounded_product S F C E A D hE hD scale factorBound
  have step₂ := bounded_product (qmul S F) F (C*A) (E*D) A D d₁ hD step₁ factorBound
  have step₃ := bounded_product (qmul (qmul S F) F) F ((C*A)*A) ((E*D)*D) A D d₂ hD step₂ factorBound
  exact bound_congr (scale_triple_sum scaleWeight factor B s x hB).eqSymm (.eqRefl _) (.eqRefl _) step₃

/-- Transfer the three-prefix budget through the exact square-pair reindexing. -/
theorem square_sum_bound (f scaleWeight factor : PTm 2) (N y s x C E A D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (scale : Γ ⊢[PRAAx] bounded (sum scaleWeight two s) C E)
    (factorBound : Γ ⊢[PRAAx] bounded (sum factor (two*N) x) A D)
    (terms : Γ ⊢[PRAAx] rows (boxRows f) (productRows scaleWeight factor) (boxSize N)
      (pairT N y) (boxData (two*N) s x)) :
    Γ ⊢[PRAAx] bounded (sum (squareRows f) (pairSize N) (pairT N y))
      (((C*A)*A)*A) (((E*D)*D)*D) := by
  have hB := Common.one_le_two_mul N hN
  have hBox := box_bound scaleWeight factor (two*N) s x C E A D hB hE hD scale factorBound
  have denom := positive_product _ D (positive_product _ D (positive_product E D hE hD) hD) hD
  exact bound_congr (square_reindex_sum f N y hN).eqSymm (.eqRefl _) (.eqRefl _)
    (sum_bound _ _ _ _ _ _ _ denom terms hBox)

theorem square_sum_bound_occupied (f scaleWeight factor : PTm 2) (N y s x C E A D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (scale : Γ ⊢[PRAAx] bounded (sum scaleWeight two s) C E)
    (factorBound : Γ ⊢[PRAAx] bounded (sum factor (two*N) x) A D)
    (scaleRows : Γ ⊢[PRAAx] positiveTerms scaleWeight two s)
    (factorRows : Γ ⊢[PRAAx] positiveTerms factor (two*N) x)
    (occupied : Γ ⊢[PRAAx] occupiedRows f scaleWeight factor N y s x) :
    Γ ⊢[PRAAx] bounded (sum (squareRows f) (pairSize N) (pairT N y))
      (((C*A)*A)*A) (((E*D)*D)*D) :=
  square_sum_bound f scaleWeight factor N y s x C E A D hN hE hD scale factorBound
    (box_rows_dominated f scaleWeight factor N y s x hN scaleRows factorRows occupied)

#print axioms square_sum_bound_occupied

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareFactorBoxMajorant
