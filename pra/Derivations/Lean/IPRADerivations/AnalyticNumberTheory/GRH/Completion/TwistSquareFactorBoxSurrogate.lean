import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareFactorBoxMajorant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareFactorBoxDiscrepancy
import IPRADerivations.Foundations.FiniteQueryDemand

/-!
# Literal surrogate for the occupied square-pair box

Pulling a factor-box body back by the forward address makes it an
ordinary pair body. On occupied addresses the backward read recovers
the original factor-box entry exactly.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareFactorBoxSurrogate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.ZeroTest (selectAt selectAt_of_eq_succ)
open TwistSquarePairBox (boxSize subst_boxSize)
open TwistSquarePairIndex
  (forward backward pairSize squareBit occupied_address forward_present)
open TwistSquarePairReindex (squareRows boxRows box_kept)
open TwistSquareFactorBoxMajorant (productRows product_row_at product_row_indices boxData subst_boxData occupiedRows)
open TwistSquareFactorBoxDiscrepancy (occupiedDistance)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalAxisMajorant (dominates dominates_congr rows row_at)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at)
open RationalGaussianEmbedding (axis_roundtrip axis_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem singleton_vec (x : PTm n) : (fun _ : Fin 1 => x) = ![x] := by
  funext j
  fin_cases j
  rfl

def pairBody (g : PTm 2) : PTm 2 :=
  inst2 g (forward (fstT (var 1)) (var 0)) (sndT (var 1))

private theorem pair_body_at (g : PTm 2) (N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairBody g) i (pairT N x) ≐ inst2 g (forward N i) x := by
  have read := congrInst3 (inst2 g (forward (var 0) (var 1)) (var 2))
    (fst_pair (Γ := Γ) N x) (.eqRefl i) (snd_pair N x)
  simpa [pairBody, inst2, inst3, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using read

theorem occupied_pair_at (f : PTm 2) (N x j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N)) (inside : Γ ⊢[PRAAx] lt (backward N j) (pairSize N)) :
    Γ ⊢[PRAAx] inst2 (boxRows f) j (pairT N x) ≐ inst2 f (backward N j) x := by
  let i := backward N j
  have read := congrInst3 (selectAt (squareBit (var 0) (var 1)) qzero (inst2 f (var 1) (var 2)))
    (fst_pair (Γ := Γ) N x) (.eqRefl i) (snd_pair N x)
  have masked : Γ ⊢[PRAAx] inst2 (squareRows f) i (pairT N x) ≐
      selectAt (squareBit N i) qzero (inst2 f i x) := by
    simpa [squareRows, inst2, inst3, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using read
  have kept := (occupied_address N j hN hj inside).andE₁
  exact (box_kept f N x j inside).eqTrans
    (masked.eqTrans (selectAt_of_eq_succ _ _ kept))

theorem occupied_surrogate_at (g : PTm 2) (N x j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N)) (inside : Γ ⊢[PRAAx] lt (backward N j) (pairSize N)) :
    Γ ⊢[PRAAx] inst2 (boxRows (pairBody g)) j (pairT N (pairT N x)) ≐ inst2 g j x := by
  let i := backward N j
  have hit := occupied_address N j hN hj inside
  have index := (forward_present N i hit.andE₁).eqTrans hit.andE₂
  exact (occupied_pair_at (pairBody g) N (pairT N x) j hN hj inside).eqTrans
    ((pair_body_at g N x i).eqTrans (congrInst2 g index (.eqRefl x)))

private theorem product_dominated (u v q r : PTm n)
    (hq : Γ ⊢[PRAAx] dominates u q) (hr : Γ ⊢[PRAAx] dominates v r) :
    Γ ⊢[PRAAx] dominates (qmul u v) (qmul q r) := by
  have hc := GaussianRationalSyntheticDivision.qmul_congr (.eqRefl q) (axis_roundtrip r hr.andE₁)
  have read := (congrFst ((GaussianRationalSyntheticCoefficientValues.qmul_recode_right q r).eqSymm.eqTrans hc)).eqTrans
    (RationalGaussianRealPart.real_product q (fstT r))
  exact .andI (axis_multiply _ _ hq.andE₁ hr.andE₁)
    (GaussianRationalSumMajorant.majorized_congr (.eqRefl _) read.eqSymm
      (GaussianRationalSumMajorant.majorized_multiply _ _ _ _ hq.andE₂ hr.andE₂))

private theorem product_row_dominated (scale factor scaleMajorant factorMajorant : PTm 2)
    (N s x S X j : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j (boxSize N))
    (hs : Γ ⊢[PRAAx] rows scale scaleMajorant two s S)
    (hf : Γ ⊢[PRAAx] rows factor factorMajorant (two*N) x X) :
    Γ ⊢[PRAAx] dominates (inst2 (productRows scale factor) j (boxData (two*N) s x))
      (inst2 (productRows scaleMajorant factorMajorant) j (boxData (two*N) S X)) := by
  let B := two*N
  have h := product_row_indices N j hN hj
  have hS := row_at scale scaleMajorant two s S _ hs h.andE₁
  have hg := row_at factor factorMajorant B x X _ hf h.andE₂.andE₁
  have hu := row_at factor factorMajorant B x X _ hf h.andE₂.andE₂.andE₁
  have hv := row_at factor factorMajorant B x X _ hf h.andE₂.andE₂.andE₂
  exact dominates_congr (product_row_at scale factor B s x j).eqSymm
    (product_row_at scaleMajorant factorMajorant B S X j).eqSymm
    (product_dominated _ _ _ _ (product_dominated _ _ _ _ (product_dominated _ _ _ _ hS hg) hu) hv)

/-- The positive scale and factor majorants lift to the occupied surrogate. -/
theorem occupied_product_majorant (scale factor scaleMajorant factorMajorant : PTm 2)
    (N s x S X : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hs : Γ ⊢[PRAAx] rows scale scaleMajorant two s S)
    (hf : Γ ⊢[PRAAx] rows factor factorMajorant (two*N) x X) :
    Γ ⊢[PRAAx] occupiedRows (pairBody (productRows scale factor)) scaleMajorant factorMajorant N
      (pairT N (boxData (two*N) s x)) S X := by
  ipra_enter [hj, inside] with [hN, hs, hf] using [subst_boxSize, subst_boxData]
  let N' := Syn.shift N
  let s' := Syn.shift s
  let x' := Syn.shift x
  let S' := Syn.shift S
  let X' := Syn.shift X
  let j : PTm (n+1) := var 0
  have h := product_row_dominated scale factor scaleMajorant factorMajorant N' s' x' S' X' j hN hj hs hf
  exact dominates_congr (occupied_surrogate_at (productRows scale factor) N'
    (boxData (two*N') s' x') j hN hj inside).eqSymm (.eqRefl _) h

def occupiedRowDistance (f g cost : PTm 2) (N x y c D : PTm n) : Fm PTm n := .all
  (lt (var 0) (boxSize (Syn.shift N)) ⟶
    lt (backward (Syn.shift N) (var 0)) (pairSize (Syn.shift N)) ⟶
      distanceBounded (inst2 f (backward (Syn.shift N) (var 0)) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y)) (inst2 cost (var 0) (Syn.shift c)) (Syn.shift D))
ipra_subst occupiedRowDistance [Syn.subst_shift, Syn.shift_subst]

private theorem occupied_row_distance_at (f g cost : PTm 2) (N x y c D j : PTm n)
    (h : Γ ⊢[PRAAx] occupiedRowDistance f g cost N x y c D)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N)) (inside : Γ ⊢[PRAAx] lt (backward N j) (pairSize N)) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f (backward N j) x) (inst2 g j y) (inst2 cost j c) D := by
  refine .impE (.impE ?_ hj) inside
  simpa [occupiedRowDistance] using h.allE j

/-- The maximum of the literal per-address costs gives one uniform surrogate radius. -/
theorem uniform_surrogate_distance (f g cost : PTm 2) (N x y c D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] occupiedRowDistance f g cost N x y c D) :
    Γ ⊢[PRAAx] occupiedDistance f (pairBody g) N x (pairT N y) (finiteMaximum cost (boxSize N) c) D := by
  ipra_enter [hj, inside] with [hN, hD, h] using [subst_boxSize, subst_occupiedRowDistance]
  let N' := Syn.shift N
  let x' := Syn.shift x
  let y' := Syn.shift y
  let c' := Syn.shift c
  let D' := Syn.shift D
  let j : PTm (n+1) := var 0
  have hNear := occupied_row_distance_at f g cost N' x' y' c' D' j h hj inside
  have hMax := finiteMaximum_at cost (x := c') hj
  exact distance_congr (occupied_pair_at f N' x' j hN hj inside).eqSymm
    (occupied_surrogate_at g N' y' j hN hj inside).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_same hD hMax hNear)

#print axioms occupied_product_majorant
#print axioms uniform_surrogate_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareFactorBoxSurrogate
