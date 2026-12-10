import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverVertex

/-!
# The nearest grid point of a canonical point

Coordinates of `HighStageRootsRegion`: a canonical Gaussian rational `ρ` in the chart anchored at
`J` has `D = rawDen ρ`, `P = realPositive J ρ`, `N = realNegative ρ`, `P′ = imagPositive ρ`,
`N′ = imagNegative ρ`, `x = rootAbscissa J ρ = P ∸ N`: `Re s = x/D`, `Im s = (P′ − N′)/D`.

For a grid denominator `S ≥ 1` the grid point selected for `ρ` is defined by floors:

    `gridAbscissa J S ρ = ⌊S·x/D⌋ + 1`                      (`a`: `Re s < a/S ≤ Re s + 1/S`),
    `gridUp S ρ   = ⌊S·(P′ ∸ N′)/D⌋`                        (`j⁺`),
    `gridDown S ρ = ⌊S·(N′ ∸ P′)/D⌋`                        (`j⁻`; one of `j⁺`, `j⁻` is `0`),
    `nearest J S ρ = signedVertex J S a j⁺ j⁻ = (a/S − anchor J) + ((j⁺ − j⁻)/S)·√−1`.

The abscissa is rounded UP (strictly), so that the grid point is strictly to the right of `ρ`; the
modulus of the ordinate is rounded DOWN, so that the grid point is not higher than `ρ`.

## Results (arbitrary terms, arbitrary context)

* `floor_bounds`, `floor_zero`: `D·⌊x/D⌋ ≤ x ≤ D·⌊x/D⌋ + D`; `⌊0/D⌋ = 0`;
* `abscissa_bounds`: `S·x < D·a ≤ S·x + D`;
* `ordinate_close`: `|S·(P′ − N′) − D·(j⁺ − j⁻)| ≤ D` (two cleared inequalities; both signs of the
  ordinate);
* `nearest_canonical`;
* `nearest_distance` (**the distance**): for a canonical `ρ` with `N ≤ P` and `S ≥ 1`:
  `|ρ − nearest J S ρ| ≤ 2/S` (`distanceBounded ρ (nearest J S ρ) 2 S`; the sharp bound is `√2/S`);
* `nearest_upper`: if `N′ ≤ P′` (`Im s ≥ 0`), then
  `nearest J S ρ ≐ centeredVertex J S 0 a j⁺`, a point of the mesh
  `VerticalSegmentMesh.vertPoint` with the foot `a`;
* `nearest_lower`: if `P′ ≤ N′` (`Im s ≤ 0`), then `nearest J S ρ ≐ mirrorVertex J S a j⁻`, a
  point of `VerticalSegmentMesh.mirrorPoint`;
* the index ranges:
  `abscissa_right`: `P < 2D + N` (`Re s < 2`) gives `a ≤ 2S`;
  `abscissa_half`: `D + 2N ≤ 2P` (`Re s ≥ 1/2`) gives `S ≤ 2a`;
  `abscissa_cut`: `Re s > 1/2 + 1/(16T) − e/G` (the cleared inequality of
  `HighStageRootsCut.cutContext`) gives `(8T+1)·G·S < 16T·(G·a + e·S)`, i.e. the same inequality
  for `a/S`;
  `abscissa_left`: hence `lo ≤ a` for every `lo` with `lo/S ≤ 1/2 + 1/(16T) − e/G + 1/S`
  (`16T·(G·lo + e·S) ≤ (8T+1)·G·S + 16T·G`);
  `up_range`, `down_range`: `|Im s| ≤ U/Sr + e/G` (the cleared inequalities of the enlarged
  rectangle) give `j⁺, j⁻ ≤ Nj` for every `Nj` with `Nj/S ≥ U/Sr + e/G`
  (`S·(G·U + Sr·e) ≤ G·Sr·Nj`);
  `report_height`: `Nj = (J+2)·S` is such a bound if `U ≤ Sr·(J+1)` and `e ≤ G`;
* `nearest_position`: for `1/2 ≤ Re s < 2` and `|Im s| ≤ J + 8`:
  `|nearest J S ρ| ≤ (40·anchor J − 19)/40`, the position of `FloorFromMarginCaps.wide_caps`.

Not proved here: nothing about a table; the hypotheses displayed are all there is.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GridCoverNearest

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open VerticalSegmentVertex (mirrorVertex)
open GridCoverVertex (signedVertex signed_vertex_canonical signed_upper signed_lower
  canonical_signed signed_distance signed_position)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Floors -/

/-- `D·⌊x/D⌋ ≤ x ≤ D·⌊x/D⌋ + D`. -/
theorem floor_bounds (x D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (D*quo x D) x ⋏ le x (D*quo x D+D) :=
  have hd := Common.pos_of_one_le hD
  .andI (Division.mul_quo_le hd) (by ipra_le sl (Division.lt_mul_succ_quo (x := x) hd) + 1)

/-- `⌊x/D⌋ = 0` for `x = 0`. -/
theorem floor_zero (x D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] x ≐ zero) :
    Γ ⊢[PRAAx] quo x D ≐ zero :=
  (monus_zero _).eqSymm.eqTrans (le_congr (.eqRefl _) hx (Division.quo_le_self (Common.pos_of_one_le hD)))

/-- The two floors of the ordinate, for `b ≤ p` (the ordinate `p − b` is not negative). -/
theorem ordinate_case (S p b D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le b p) :
    Γ ⊢[PRAAx] le (S*p+D*quo (S*monus b p) D) (D*quo (S*monus p b) D+S*b+D) ⋏
      le (D*quo (S*monus p b) D+S*b) (S*p+D*quo (S*monus b p) D+D) := by
  have fb := floor_bounds (S*monus p b) D hD
  have e1 := natEq ((congrMul (.eqRefl S) (eq_add_of_le h)).eqTrans (mul_add S b (monus p b)))
  exact .andI
    (by ipra_le sl fb.andE₂ + sl (floor_bounds (S*monus b p) D hD).andE₁ with
      e1 + natEq ((congrMul (.eqRefl S) (h : Γ ⊢[PRAAx] monus b p ≐ zero)).eqTrans (mul_zero S)))
    (by ipra_le sl fb.andE₁ + 𝔞 D*𝔞 (quo (S*monus b p) D) + 𝔞 D with e1)

/-- **The floors of the ordinate are within `D` of it**, for both signs:
`|S·(p − b) − D·(⌊S(p∸b)/D⌋ − ⌊S(b∸p)/D⌋)| ≤ D`. -/
theorem ordinate_close (S p b D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (S*p+D*quo (S*monus b p) D) (D*quo (S*monus p b) D+S*b+D) ⋏
      le (D*quo (S*monus p b) D+S*b) (S*p+D*quo (S*monus b p) D+D) :=
  (le_total b p).orE (ordinate_case S p b D hD.wk Prf.hyp0)
    (by have c := ordinate_case S b p D hD.wk (Prf.hyp0 : (le p b :: Γ) ⊢[PRAAx] le p b)
        exact .andI (by ipra_le sl c.andE₂) (by ipra_le sl c.andE₁))

/-- `⌊S·(p ∸ b)/D⌋ ≤ H·S` if `p ≤ D·H + b`. -/
theorem floor_range (S p b D H : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le p (D*H+b)) : Γ ⊢[PRAAx] le (quo (S*monus p b) D) (H*S) :=
  (le_total b p).orE
    (Common.mul_cancel_le hD.wk (by
      ipra_le sl (floor_bounds (S*monus p b) D hD.wk).andE₁ + 𝔞 S*sl h.wk with
        𝔞 S*natEq (eq_add_of_le (Prf.hyp0 : (le b p :: Γ) ⊢[PRAAx] le b p))))
    (le_congr (floor_zero (S*monus p b) D hD.wk
      ((congrMul (.eqRefl S) (Prf.hyp0 : (le p b :: Γ) ⊢[PRAAx] monus p b ≐ zero)).eqTrans
        (mul_zero S))).eqSymm (.eqRefl _) (zero_le (H*S)))

/-- **The floor of the modulus of the ordinate in the enlarged rectangle.** If
`(p − b)/D ≤ U/Sr + e/G` (cleared as in `HighStageRootsCut.cutContext`) and
`Nj/S ≥ U/Sr + e/G`, then `⌊S·(p ∸ b)/D⌋ ≤ Nj`. -/
theorem ordinate_range (S p b D G Sr U e Nj : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hGS : Γ ⊢[PRAAx] le one (G*Sr))
    (up : Γ ⊢[PRAAx] le (G*(Sr*p)) (G*(U*D+Sr*b)+Sr*(e*D)))
    (hNj : Γ ⊢[PRAAx] le (S*(G*U+Sr*e)) ((G*Sr)*Nj)) :
    Γ ⊢[PRAAx] le (quo (S*monus p b) D) Nj :=
  (le_total b p).orE
    (Common.mul_cancel_le (Common.one_le_mul _ _ hGS.wk hD.wk) (by
      ipra_le 𝔞 D*sl hNj.wk + 𝔞 G*𝔞 Sr*sl (floor_bounds (S*monus p b) D hD.wk).andE₁ +
        𝔞 S*sl up.wk with
        𝔞 G*𝔞 S*𝔞 Sr*natEq (eq_add_of_le (Prf.hyp0 : (le b p :: Γ) ⊢[PRAAx] le b p))))
    (le_congr (floor_zero (S*monus p b) D hD.wk
      ((congrMul (.eqRefl S) (Prf.hyp0 : (le p b :: Γ) ⊢[PRAAx] monus p b ≐ zero)).eqTrans
        (mul_zero S))).eqSymm (.eqRefl _) (zero_le Nj))

/-- **The height `(J+2)·S` bounds the rows of the grid points of the report rectangle**: if
`U ≤ Sr·(J+1)` and `e ≤ G`, then `S·(G·U + Sr·e) ≤ G·Sr·((J+2)·S)`. -/
theorem report_height (S J G Sr U e : PTm n) (hU : Γ ⊢[PRAAx] le U (Sr*succ J))
    (he : Γ ⊢[PRAAx] le e G) :
    Γ ⊢[PRAAx] le (S*(G*U+Sr*e)) ((G*Sr)*((J+two)*S)) := by
  ipra_le 𝔞 S*𝔞 G*sl hU + 𝔞 S*𝔞 Sr*sl he

/-! ### The grid point -/

/-- The column of the grid point: `⌊S·x/D⌋ + 1`. -/
def gridAbscissa (J S r : PTm n) : PTm n := succ (quo (S*rootAbscissa J r) (rawDen r))

/-- The row of the grid point above the axis: `⌊S·(P′ ∸ N′)/D⌋`. -/
def gridUp (S r : PTm n) : PTm n :=
  quo (S*monus (imagPositive r) (imagNegative r)) (rawDen r)

/-- The row of the grid point below the axis: `⌊S·(N′ ∸ P′)/D⌋`. -/
def gridDown (S r : PTm n) : PTm n :=
  quo (S*monus (imagNegative r) (imagPositive r)) (rawDen r)

/-- **The grid point of the denominator `S` selected for `r`.** -/
def nearest (J S r : PTm n) : PTm n :=
  signedVertex J S (gridAbscissa J S r) (gridUp S r) (gridDown S r)

section Point

variable (J S r : PTm n)

theorem nearest_canonical (hS : Γ ⊢[PRAAx] le one S) : Γ ⊢[PRAAx] canonical (nearest J S r) :=
  signed_vertex_canonical _ _ _ _ _ hS

/-- `S·x < D·a ≤ S·x + D`. -/
theorem abscissa_bounds :
    Γ ⊢[PRAAx] lt (S*rootAbscissa J r) (rawDen r*gridAbscissa J S r) ⋏
      le (rawDen r*gridAbscissa J S r) (S*rootAbscissa J r+rawDen r) :=
  have hd := Common.pos_of_one_le (raw_den_positive (Γ := Γ) r)
  .andI (Division.lt_mul_succ_quo hd)
    (by dsimp only [gridAbscissa]; ipra_le sl (Division.mul_quo_le (x := S*rootAbscissa J r) hd))

/-- **The distance from a canonical point to its grid point is at most `2/S`.** -/
theorem nearest_distance (hc : Γ ⊢[PRAAx] canonical r) (hS : Γ ⊢[PRAAx] le one S)
    (order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r)) :
    Γ ⊢[PRAAx] distanceBounded r (nearest J S r) two S :=
  have hD := raw_den_positive (Γ := Γ) r
  have ab := abscissa_bounds (Γ := Γ) J S r
  have oc := ordinate_close S (imagPositive r) (imagNegative r) (rawDen r) hD
  bound_congr (qsub_congr (canonical_signed J r hc order) (.eqRefl _)) (.eqRefl _) (.eqRefl _)
    (signed_distance J (rawDen r) S (rootAbscissa J r) (imagPositive r) (imagNegative r)
      (gridAbscissa J S r) (gridUp S r) (gridDown S r) hD hS (le_of_lt ab.andE₁) ab.andE₂
      oc.andE₁ oc.andE₂)

/-- **Above the axis the grid point is a point of the vertical mesh with the foot `a`.** -/
theorem nearest_upper (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] le (imagNegative r) (imagPositive r)) :
    Γ ⊢[PRAAx] nearest J S r ≐ centeredVertex J S zero (gridAbscissa J S r) (gridUp S r) :=
  signed_upper _ _ _ _ _ hS (floor_zero _ _ (raw_den_positive r)
    ((congrMul (.eqRefl S) (h : Γ ⊢[PRAAx] monus (imagNegative r) (imagPositive r) ≐ zero)).eqTrans
      (mul_zero S)))

/-- **Below the axis the grid point is a point of the mirror mesh with the foot `a`.** -/
theorem nearest_lower (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] le (imagPositive r) (imagNegative r)) :
    Γ ⊢[PRAAx] nearest J S r ≐ mirrorVertex J S (gridAbscissa J S r) (gridDown S r) :=
  signed_lower _ _ _ _ _ hS (floor_zero _ _ (raw_den_positive r)
    ((congrMul (.eqRefl S) (h : Γ ⊢[PRAAx] monus (imagPositive r) (imagNegative r) ≐ zero)).eqTrans
      (mul_zero S)))

/-! ### The index ranges -/

/-- `Re s < 2` gives `a ≤ 2S`. -/
theorem abscissa_right (hS : Γ ⊢[PRAAx] le one S)
    (order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r))
    (right : Γ ⊢[PRAAx] lt (realPositive J r) (two*rawDen r+realNegative r)) :
    Γ ⊢[PRAAx] le (gridAbscissa J S r) (two*S) := by
  have ex : Γ ⊢[PRAAx] realPositive J r ≐ realNegative r+rootAbscissa J r := eq_add_of_le order
  exact Division.quo_lt_of_lt_mul (Common.pos_of_one_le (raw_den_positive (Γ := Γ) r))
    (lt_congr (.eqRefl _) (by ipra_ring) (Order.mul_lt_mul_left hS
      ((by ipra_le sl (right : Γ ⊢[PRAAx] le (succ (realPositive J r)) _) with natEq ex :
        Γ ⊢[PRAAx] le (succ (rootAbscissa J r)) (two*rawDen r)) :
        Γ ⊢[PRAAx] lt (rootAbscissa J r) (two*rawDen r))))

/-- `Re s ≥ 1/2` gives `S ≤ 2a`. -/
theorem abscissa_half
    (order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r))
    (half : Γ ⊢[PRAAx] le (rawDen r+two*realNegative r) (two*realPositive J r)) :
    Γ ⊢[PRAAx] le S (two*gridAbscissa J S r) := by
  have ex : Γ ⊢[PRAAx] realPositive J r ≐ realNegative r+rootAbscissa J r := eq_add_of_le order
  exact Common.mul_cancel_le (raw_den_positive r) (by
    ipra_le 2*sl (le_of_lt (abscissa_bounds (Γ := Γ) J S r).andE₁) + 𝔞 S*sl half with 2*𝔞 S*natEq ex)

/-- **The column of the grid point is strictly to the right of the lowered cut**:
`Re s > 1/2 + 1/(16T) − e/G` gives `a/S > 1/2 + 1/(16T) − e/G`. -/
theorem abscissa_cut (T G e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r))
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*(G*rawDen r)+(num 16*T)*(G*realNegative r))
      ((num 16*T)*(G*realPositive J r+e*rawDen r))) :
    Γ ⊢[PRAAx] lt ((num 8*T+one)*(G*S)) ((num 16*T)*(G*gridAbscissa J S r+e*S)) := by
  have ex : Γ ⊢[PRAAx] realPositive J r ≐ realNegative r+rootAbscissa J r := eq_add_of_le order
  exact Order.lt_of_mul_lt_mul_left (c := rawDen r) (by
    ipra_le 𝔞 S*sl (cut : Γ ⊢[PRAAx] le (succ _) _) +
      16*𝔞 T*𝔞 G*sl ((abscissa_bounds (Γ := Γ) J S r).andE₁ : Γ ⊢[PRAAx] le (succ _) _) +
      sl hS + 16*𝔞 T*𝔞 G with 16*𝔞 T*𝔞 G*𝔞 S*natEq ex)

/-- **The leftmost column.** If `lo/S ≤ 1/2 + 1/(16T) − e/G + 1/S`, then `lo ≤ a`. -/
theorem abscissa_left (T G e lo : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hT : Γ ⊢[PRAAx] le one T) (hG : Γ ⊢[PRAAx] le one G)
    (order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r))
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*(G*rawDen r)+(num 16*T)*(G*realNegative r))
      ((num 16*T)*(G*realPositive J r+e*rawDen r)))
    (hlo : Γ ⊢[PRAAx] le ((num 16*T)*(G*lo+e*S)) ((num 8*T+one)*(G*S)+(num 16*T)*G)) :
    Γ ⊢[PRAAx] le lo (gridAbscissa J S r) := by
  have _ := And.intro hT hG
  exact Order.le_of_lt_succ (Order.lt_of_mul_lt_mul_left (c := (num 16*T)*G) (by
    ipra_le sl hlo + sl (abscissa_cut J S r T G e hS order cut : Γ ⊢[PRAAx] le (succ _) _)))

/-- The row above the axis: `Im s ≤ U/Sr + e/G` and `Nj/S ≥ U/Sr + e/G` give `j⁺ ≤ Nj`. -/
theorem up_range (G Sr U e Nj : PTm n) (hGS : Γ ⊢[PRAAx] le one (G*Sr))
    (up : Γ ⊢[PRAAx] le (G*(Sr*imagPositive r))
      (G*(U*rawDen r+Sr*imagNegative r)+Sr*(e*rawDen r)))
    (hNj : Γ ⊢[PRAAx] le (S*(G*U+Sr*e)) ((G*Sr)*Nj)) :
    Γ ⊢[PRAAx] le (gridUp S r) Nj :=
  ordinate_range S (imagPositive r) (imagNegative r) (rawDen r) G Sr U e Nj (raw_den_positive r)
    hGS up hNj

/-- The row below the axis: `Im s ≥ −U/Sr − e/G` and `Nj/S ≥ U/Sr + e/G` give `j⁻ ≤ Nj`. -/
theorem down_range (G Sr U e Nj : PTm n) (hGS : Γ ⊢[PRAAx] le one (G*Sr))
    (down : Γ ⊢[PRAAx] le (G*(Sr*imagNegative r))
      (G*(U*rawDen r+Sr*imagPositive r)+Sr*(e*rawDen r)))
    (hNj : Γ ⊢[PRAAx] le (S*(G*U+Sr*e)) ((G*Sr)*Nj)) :
    Γ ⊢[PRAAx] le (gridDown S r) Nj :=
  ordinate_range S (imagNegative r) (imagPositive r) (rawDen r) G Sr U e Nj (raw_den_positive r)
    hGS down hNj

/-- **The position of the grid point**, for `1/2 ≤ Re s < 2` and `|Im s| ≤ J + 8`:
`|nearest J S r| ≤ (40·anchor J − 19)/40`. -/
theorem nearest_position (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le (rawDen r+two*realNegative r) (two*realPositive J r))
    (right : Γ ⊢[PRAAx] lt (realPositive J r) (two*rawDen r+realNegative r))
    (down : Γ ⊢[PRAAx] le (imagNegative r) (rawDen r*(J+num 8)+imagPositive r))
    (up : Γ ⊢[PRAAx] le (imagPositive r) (rawDen r*(J+num 8)+imagNegative r)) :
    Γ ⊢[PRAAx] bounded (nearest J S r) (monus (num 40*anchor J) (num 39)+num 20) (num 40) :=
  have hD := raw_den_positive (Γ := Γ) r
  have order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r) := by ipra_le! with [half]
  signed_position J S _ _ _ hS (abscissa_half J S r order half)
    (by ipra_le sl (abscissa_right J S r hS order right) + 2*𝔞 S)
    (by dsimp only [gridUp]; ipra_le sl (floor_range S (imagPositive r) (imagNegative r) (rawDen r) (J+num 8) hD up) + 4*𝔞 S)
    (by dsimp only [gridDown]; ipra_le sl (floor_range S (imagNegative r) (imagPositive r) (rawDen r) (J+num 8) hD down) + 4*𝔞 S)

end Point

#print axioms ordinate_close
#print axioms ordinate_range
#print axioms report_height
#print axioms nearest_canonical
#print axioms abscissa_bounds
#print axioms nearest_distance
#print axioms nearest_upper
#print axioms nearest_lower
#print axioms abscissa_right
#print axioms abscissa_half
#print axioms abscissa_cut
#print axioms abscissa_left
#print axioms up_range
#print axioms down_range
#print axioms nearest_position

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GridCoverNearest
