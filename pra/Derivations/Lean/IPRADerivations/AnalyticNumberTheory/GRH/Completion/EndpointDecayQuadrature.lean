import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EndpointDecayRow

/-!
# The prime Mellin quadrature against its Dirichlet prefix with a harmonic endpoint error

`PrimeRemainderMellinFiniteDirichlet.finite_strict_right_dirichlet` compares the prime Mellin quadrature of a
source `g` at the cutoff `T = E^W` with the cutoff Dirichlet prefix within

  `mass·(8B + 1)/(S·E)`,   `mass = Σ_{m ≤ N} m·c(m)`,  `S = sourceMass`,

(`c(m) = arithmeticCoefficient`, `N` the source cutoff): each live row carries the weight `m·c(m)/S` and its
upper endpoint was bounded by `8B/E`, and the grid error by `mass/(S·E)`. With the decaying endpoint bound of
`EndpointDecayRow` the factor `m` cancels. Results:

* `harmonicBody`, `harmonicMass g x = Σ_{j < N} c(j+1)`: the harmonic mass, the row weights without the factor `m`.
* `mask_pay`: the arithmetic behind the cancellation, `mask(m,T)·(4T + 8m)·m ≤ 12·m·T` (the mask is `[m ≤ T]`).
* `cutoff_to_atom_decay`: one row, `|row_m(Dirichlet) − row_m(cutoff)| ≤ c(m)·12B/(S·E)`.
* `cutoff_without_endpoints_decay`: the cutoff sum against the Dirichlet prefix within
  `harmonicMass·12B/(S·E)`.
* `finite_strict_right_dirichlet_decay`: the quadrature against the Dirichlet prefix within
  `decayError g B G x/(S·E)`, `decayError = harmonicMass·12B + G`, for any grid budget `G` with
  `E·mass·(primitiveCost + cost) ≤ G·nodeDen` (`gridPaid`). This is `finite_strict_right_dirichlet` with the same
  conclusion shape (denominator `sourceMass·E`), so a restated `MellinBridgeClassSum` step 1 takes it unchanged, with
  `quadratureError` replaced by `(count q + 1)·decayError`.

Not proved here (explicit hypotheses): the clock condition `E^W·E ≤ 2^p` (`paid`, stronger than the `E ≤ 2^p` of the
original), the grid budget `gridPaid` at the chosen `G`, and the quadrature hypotheses `ready`, `covers`, `gap`,
`zeroOffset` as in the original. The size of `harmonicMass/S` is bounded in `EndpointDecayHarmonic`; whether the
grid clock can pay `E·mass·cost ≤ G·nodeDen` with `G` of size `S` (it needs `nodeDen ≳ E·cost·mass/S`, and
`mass/S ≈ N`) under the constraint `2·gridClock ≤ p` of `ready` is not addressed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.EndpointDecayQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qsub_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (mask cost)
open PrimeRemainderMellinDirichletAtom (endpoint atom)
open PrimeRemainderMellinDirichletPrefix
  (cutoffColumn cutoffBody cutoffSum cutoff_body_at finite_cutoff_dirichlet mesh_ends_at_cutoff mesh_starts_at_one panels)
open PrimeRemainderMellinFiniteDirichlet (dirichletColumn dirichletBody dirichletSum dirichlet_body_at)
open PrimeRemainderMellinPrimePrimitive (ready subst_ready mass)
open PrimeRemainderMellinPrimeRows (primeRow sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeRemainderMellinStrictRight (gap subst_gap)
open PrimeRemainderMellinWeightedFold (weightedTerms weighted_sum_distance)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open EndpointDecayRow (endpoint_decay_general)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The harmonic row weight `c(j+1)`: the arithmetic coefficient of the row `m = j + 1`. -/
def harmonicBody (g : Grid) : PTm 2 := inst2 (arithmeticCoefficient g.source) (succ (var 0)) (var 1)

/-- The harmonic mass `Σ_{j < N} c(j+1)` of the source below its cutoff. -/
def harmonicMass (g : Grid) (x : PTm n) : PTm n := ap2 (sumF (harmonicBody g)) (scalarAt g.source.cutoff x) x

theorem harmonic_at (g : Grid) (j x : PTm n) :
    inst2 (harmonicBody g) j x = inst2 (arithmeticCoefficient g.source) (succ j) x := by
  change Syn.subst ![j,x] (harmonicBody g) = _
  simp only [harmonicBody,PTm.subst_succ,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- **The mask pays the decay.** `mask(m,T)·D(4T + 8m)·(m·E) ≤ 12D·(m·T·E)`: on a live row `m ≤ T`, and a
dead row has mask zero. -/
theorem mask_pay (m T D E : PTm n) :
    Γ ⊢[PRAAx] le ((mask m T*(D*((num 4)*T+(num 8)*m)))*(m*E)) (((num 12)*D)*(one*((m*T)*E))) := by
  refine .orE (Common.eqb_zero_or_one (monus m T) zero) ?_ ?_
  · have e : (eqb (monus m T) zero ≐ zero) :: Γ ⊢[PRAAx]
        (mask m T*(D*((num 4)*T+(num 8)*m)))*(m*E) ≐ zero :=
      (congrMul (congrMul Prf.hyp0 (.eqRefl _)) (.eqRefl _)).eqTrans
        ((congrMul (zero_mul _) (.eqRefl _)).eqTrans (zero_mul _))
    exact le_congr e.eqSymm (.eqRefl _) (zero_le _)
  · have hmT : (eqb (monus m T) zero ≐ one) :: Γ ⊢[PRAAx] le m T := Common.eq_of_eqb Prf.hyp0
    have grow := mul_le_mul_right (D*(m*E)) (add_le_add_left ((num 4)*T) (mul_le_mul_left (num 8) hmT))
    have e : (eqb (monus m T) zero ≐ one) :: Γ ⊢[PRAAx]
        (mask m T*(D*((num 4)*T+(num 8)*m)))*(m*E) ≐ ((num 4)*T+(num 8)*m)*(D*(m*E)) :=
      (congrMul (congrMul Prf.hyp0 (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring)
    exact le_congr e.eqSymm (by ipra_ring) grow

/-- **One row with a harmonic weight.** The row's Dirichlet atom against its cutoff column, within
`c(m)·12B/(S·E)`. -/
theorem cutoff_to_atom_decay (g : Grid) (p z B : PTm 1) (R E W N j x : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paid : Γ ⊢[PRAAx] le (pw E W*E) (unit (scalarAt p x)))
    (hg : Γ ⊢[PRAAx] gap (scalarAt z x) (scalarAt B x) W)
    (h : Γ ⊢[PRAAx] ready g p z B R (pw E W) N x) :
    Γ ⊢[PRAAx] distanceBounded (dirichletColumn g p z B (pw E W) j x) (cutoffColumn g p z B (pw E W) j x)
      (inst2 (harmonicBody g) j x*((num 12)*scalarAt B x)) (sourceMass g.source x*E) := by
  let T := pw E W
  let P := scalarAt p x
  let Z := scalarAt z x
  let D := scalarAt B x
  let m := succ j
  let b := nodeDen g x
  let S := sourceMass g.source x
  let F := primeRow g.source m x
  let M := radiusPoint (mask m T) one
  let A := atom P Z D m one
  let K := endpoint P Z D m (T*b) b
  let C := (num 12)*D
  let c := inst2 (arithmeticCoefficient g.source) m x
  have hs : Γ ⊢[PRAAx] le one S := source_mass_positive g.source x
  have hSE := positive_product (Γ := Γ) _ _ hs hE
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le hE W
  have hm : Γ ⊢[PRAAx] le one m := Common.one_le_succ _
  have hmE : Γ ⊢[PRAAx] le one (m*E) := positive_product _ _ hm hE
  have hmTE : Γ ⊢[PRAAx] le one ((m*T)*E) := positive_product _ _ (positive_product _ _ hm hT) hE
  have far : Γ ⊢[PRAAx] bounded K (D*((num 4)*T+(num 8)*m)) ((m*T)*E) :=
    endpoint_decay_general P Z R D m E W b hE hW hR (unit_positive _) hm
      paid h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₁ hg
  have maskB : Γ ⊢[PRAAx] bounded M (mask m T) one := radius_bounded (mask m T) one (le_refl _)
  have raw : Γ ⊢[PRAAx] bounded (qmul M K) (mask m T*(D*((num 4)*T+(num 8)*m))) (one*((m*T)*E)) :=
    bounded_product M K (mask m T) one (D*((num 4)*T+(num 8)*m)) ((m*T)*E) (le_refl one) hmTE maskB far
  have masked : Γ ⊢[PRAAx] bounded (qmul M K) C (m*E) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) hmTE) hmE (mask_pay m T D E) raw
  have weight : Γ ⊢[PRAAx] bounded F (m*c) S := radius_bounded _ _ hs
  have lifted : Γ ⊢[PRAAx] bounded (qmul F (qmul M K)) ((m*c)*C) (S*(m*E)) :=
    bounded_product F (qmul M K) (m*c) S C (m*E) hs hmE weight masked
  have cancelled : Γ ⊢[PRAAx] bounded (qmul F (qmul M K)) (c*C) (S*E) :=
    GaussianMonicResidualRadius.bounded_cancel _ _ _ m hSE hm
      (bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) lifted)
  have read : Γ ⊢[PRAAx] cutoffColumn g p z B T j x ≐ qadd (qmul F (qmul M K)) (qmul F (qmul M A)) :=
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl F) (GaussianRationalCoefficientScaling.qmul_add M K A)).eqTrans
      (GaussianRationalCoefficientScaling.qmul_add F (qmul M K) (qmul M A))
  rw [harmonic_at]
  exact GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ hSE
    (bound_congr ((qsub_congr read (.eqRefl _)).eqTrans
      (GaussianReciprocalHorner.qsub_add_cancel (qmul F (qmul M K)) (qmul F (qmul M A)) (qmul_canonical _ _))).eqSymm
      (.eqRefl _) (.eqRefl _) cancelled)

/-- **The cutoff sum against the Dirichlet prefix with the harmonic mass.** -/
theorem cutoff_without_endpoints_decay (g : Grid) (p z B : PTm 1) (R E W N x : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paid : Γ ⊢[PRAAx] le (pw E W*E) (unit (scalarAt p x)))
    (hg : Γ ⊢[PRAAx] gap (scalarAt z x) (scalarAt B x) W)
    (h : Γ ⊢[PRAAx] ready g p z B R (pw E W) N x) :
    Γ ⊢[PRAAx] distanceBounded (dirichletSum g p z B (pw E W) x) (cutoffSum g p z B (pw E W) x)
      (harmonicMass g x*((num 12)*scalarAt B x)) (sourceMass g.source x*E) := by
  let f := dirichletBody g p z B
  let e := cutoffBody g p z B
  let k := scalarAt g.source.cutoff x
  let T := pw E W
  let C := (num 12)*scalarAt B x
  let D := sourceMass g.source x*E
  refine weighted_sum_distance f e (harmonicBody g) k (pairT T x) (pairT T x) x C D
    (positive_product _ _ (source_mass_positive g.source x) hE) ?_
  unfold weightedTerms
  ipra_enter [live] with [hE,hW,hR,paid,hg,h] using
    [subst_ready,subst_gap,subst_scalarAt,GaussianCoefficientNameBounds.subst_unit,PTm.subst_mul]
  let j : PTm (n+1) := var 0
  let y := Syn.shift x
  let Δ := lt j (Syn.shift k) :: Γ.map Fm.shift
  simpa [Δ,f,e,k,T,C,D,j,y,Syn.shift,subst_scalarAt,sourceMass,pw] using
    distance_congr (dirichlet_body_at g p z B (pw (Syn.shift E) (Syn.shift W)) j y).eqSymm
      (cutoff_body_at g p z B (pw (Syn.shift E) (Syn.shift W)) j y).eqSymm (.eqRefl _) (.eqRefl _)
      (cutoff_to_atom_decay (Γ := Δ) g p z B (Syn.shift R) (Syn.shift E) (Syn.shift W) (Syn.shift N) j y
        hE hW hR paid hg h)

/-- The numerator of the quadrature error with the harmonic endpoint error and a grid budget `G`. -/
def decayError (g : Grid) (BM : PTm 1) (G x : PTm n) : PTm n :=
  harmonicMass g x*((num 12)*scalarAt BM x)+G

/-- **The prime Mellin quadrature against the cutoff Dirichlet prefix, with a harmonic endpoint
error.** At the cutoff `E^W`, with the observation clock paying `E^W·E` and the grid clock paying
`E·mass·cost ≤ G·nodeDen`, the error is `(harmonicMass·12B + G)/(S·E)`. -/
theorem finite_strict_right_dirichlet_decay (g : Grid) (p z B : PTm 1) (R E W G x : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paid : Γ ⊢[PRAAx] le (pw E W*E) (unit (scalarAt p x)))
    (hg : Γ ⊢[PRAAx] gap (scalarAt z x) (scalarAt B x) W)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (h : Γ ⊢[PRAAx] ready g p z B R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(mass g x*(primitiveCost R (scalarAt B x) (pw E W)+cost (scalarAt B x) (pw E W))))
      (G*nodeDen g x)) :
    Γ ⊢[PRAAx] distanceBounded (dirichletSum g p z B (pw E W) x) (sum (nodeBody g p z B) (panels g (pw E W) x) x)
      (decayError g B G x) (sourceMass g.source x*E) := by
  let T := pw E W
  let S := sourceMass g.source x
  let A := mass g x
  let Cs := primitiveCost R (scalarAt B x) T+cost (scalarAt B x) T
  let b := nodeDen g x
  have hs : Γ ⊢[PRAAx] le one S := source_mass_positive g.source x
  have hD : Γ ⊢[PRAAx] le one (S*E) := positive_product _ _ hs hE
  have hnd : Γ ⊢[PRAAx] le one (S*b) := positive_product _ _ hs (unit_positive (scalarAt g.gridClock x))
  have gridT : Γ ⊢[PRAAx] le (E*(A*Cs)) (G*b) := gridPaid
  have paidRatio : Γ ⊢[PRAAx] le ((A*Cs)*(S*E)) (G*(S*b)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right S gridT)
  have quad : Γ ⊢[PRAAx] distanceBounded (cutoffSum g p z B T x) (sum (nodeBody g p z B) (panels g T x) x)
      (A*Cs) (S*b) :=
    finite_cutoff_dirichlet g p z B R T (panels g T x) x h cover (mesh_starts_at_one g x zeroOffset)
      (mesh_ends_at_cutoff g T x (pw_one_le hE W))
  have grid := distance_radius_mono _ _ _ _ G (S*E) hnd hD paidRatio quad
  exact distance_triangle_same _ _ _ _ _ _ hD
    (cutoff_without_endpoints_decay g p z B R E W (panels g T x) x hE hW hR paid hg h) grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EndpointDecayQuadrature
