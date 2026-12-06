import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinStrictRight

/-! The original finite prime Mellin quadrature approaches the literal
cutoff Dirichlet prefix on a fixed strict-right region. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinFiniteDirichlet

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_same)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bounded_product_one_left bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (mask cutoffKernel cost)
open PrimeRemainderMellinDirichletAtom (endpoint atom)
open PrimeRemainderMellinDirichletPrefix
  (cutoffColumn cutoffBody cutoffSum cutoff_body_at finite_cutoff_dirichlet mesh_ends_at_cutoff mesh_starts_at_one panels)
open PrimeRemainderMellinPrimePrimitive (ready subst_ready massBody mass mass_at)
open PrimeRemainderMellinPrimeRows (primeRow sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeRemainderMellinStrictRight (gap subst_gap original_endpoint_decay)
open PrimeRemainderMellinWeightedFold (weightedTerms weighted_sum_distance)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

def dirichletColumn (g : Grid) (p z B : PTm 1) (T j x : PTm n) : PTm n :=
  qmul (primeRow g.source (succ j) x)
    (qmul (radiusPoint (mask (succ j) T) one) (atom (scalarAt p x) (scalarAt z x) (scalarAt B x) (succ j) one))

def dirichletBody (g : Grid) (p z B : PTm 1) : PTm 2 :=
  dirichletColumn g p z B (fstT (var 1)) (var 0) (sndT (var 1))

def dirichletSum (g : Grid) (p z B : PTm 1) (T x : PTm n) : PTm n :=
  sum (dirichletBody g p z B) (scalarAt g.source.cutoff x) (pairT T x)

theorem dirichlet_body_at (g : Grid) (p z B : PTm 1) (T j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (dirichletBody g p z B) j (pairT T x) ≐ dirichletColumn g p z B T j x := by
  have nested :
      Syn.subst ![j,pairT T x] (Syn.subst ![succ (var 0),sndT (var 1)] (arithmeticCoefficient g.source)) =
        Syn.subst ![succ j,sndT (pairT T x)] (arithmeticCoefficient g.source) := by
    simp only [Syn.subst_subst]
    congr 1
    funext i
    fin_cases i <;> simp
  have read : inst2 (dirichletBody g p z B) j (pairT T x) =
      dirichletColumn g p z B (fstT (pairT T x)) j (sndT (pairT T x)) := by
    simp [inst2,dirichletBody,dirichletColumn,mask,atom,GaussianEulerPowerIncrement.point,
      primeRow,sourceMass,subst_scalarAt,nested]
  rw [read]
  ipra_congr (dirichletColumn g p z B (var 0) (var 1) (var 2) : PTm 3) with
    [fst_pair T x,.eqRefl j,snd_pair T x] using
    [dirichletColumn,mask,atom,GaussianEulerPowerIncrement.point,primeRow,sourceMass,subst_scalarAt]

private theorem cutoff_to_atom (g : Grid) (p z B : PTm 1) (R E W N j x : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paid : Γ ⊢[PRAAx] le E (unit (scalarAt p x)))
    (hg : Γ ⊢[PRAAx] gap (scalarAt z x) (scalarAt B x) W)
    (h : Γ ⊢[PRAAx] ready g p z B R (pw E W) N x) :
    Γ ⊢[PRAAx] distanceBounded (dirichletColumn g p z B (pw E W) j x) (cutoffColumn g p z B (pw E W) j x)
      (inst2 (massBody g) j x*((num 8)*scalarAt B x)) (sourceMass g.source x*E) := by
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
  let C := (num 8)*D
  let w := inst2 (massBody g) j x
  have hs : Γ ⊢[PRAAx] le one S := source_mass_positive g.source x
  have hSE := positive_product (Γ := Γ) _ _ hs hE
  have far := original_endpoint_decay P Z R D m E W b hE hW hR (unit_positive _) (Common.one_le_succ _)
    paid h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₁ hg
  have masked : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (qmul M K) C E := by
    have maskBound := bounded_radius_mono_same (Γ := Γ) (le_refl one) (Common.eqb_le_one (monus m T) zero)
      (radius_bounded (mask m T) one (le_refl _))
    exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one_left hE maskBound far)
  have weight : Γ ⊢[PRAAx] GaussianRationalMetric.bounded F w S := by
    rw [show w = succ j*inst2 (arithmeticCoefficient g.source) (succ j) x from mass_at g j x]
    exact radius_bounded _ _ hs
  have lifted := GaussianRationalReciprocal.bounded_product F (qmul M K) w S C E hs hE weight masked
  have read : Γ ⊢[PRAAx] cutoffColumn g p z B T j x ≐ qadd (qmul F (qmul M K)) (qmul F (qmul M A)) :=
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl F) (GaussianRationalCoefficientScaling.qmul_add M K A)).eqTrans
      (GaussianRationalCoefficientScaling.qmul_add F (qmul M K) (qmul M A))
  have difference : Γ ⊢[PRAAx] GaussianRationalMetric.qsub (cutoffColumn g p z B T j x)
      (dirichletColumn g p z B T j x) ≐ qmul F (qmul M K) :=
    (qsub_congr read (.eqRefl _)).eqTrans
      (GaussianReciprocalHorner.qsub_add_cancel (qmul F (qmul M K)) (qmul F (qmul M A)) (qmul_canonical _ _))
  exact GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ hSE
    (bound_congr difference.eqSymm (.eqRefl _) (.eqRefl _) lifted)

/-- Remove both upper endpoint terms with the sum of the literal
prime row masses as the error multiplier. -/
theorem cutoff_without_endpoints (g : Grid) (p z B : PTm 1) (R E W N x : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paid : Γ ⊢[PRAAx] le E (unit (scalarAt p x)))
    (hg : Γ ⊢[PRAAx] gap (scalarAt z x) (scalarAt B x) W)
    (h : Γ ⊢[PRAAx] ready g p z B R (pw E W) N x) :
    Γ ⊢[PRAAx] distanceBounded (dirichletSum g p z B (pw E W) x) (cutoffSum g p z B (pw E W) x)
      (mass g x*((num 8)*scalarAt B x)) (sourceMass g.source x*E) := by
  let f := dirichletBody g p z B
  let e := cutoffBody g p z B
  let k := scalarAt g.source.cutoff x
  let T := pw E W
  let C := (num 8)*scalarAt B x
  let D := sourceMass g.source x*E
  have hd : Γ ⊢[PRAAx] le one D := positive_product _ _ (source_mass_positive g.source x) hE
  have rows : Γ ⊢[PRAAx] weightedTerms f e (massBody g) k (pairT T x) (pairT T x) x C D := by
    unfold weightedTerms
    ipra_enter [live] with [hE,hW,hR,paid,hg,h] using
      [subst_ready,subst_gap,subst_scalarAt,GaussianCoefficientNameBounds.subst_unit]
    let j : PTm (n+1) := var 0
    let y := Syn.shift x
    let Δ := lt j (Syn.shift k) :: Γ.map Fm.shift
    let T' := pw (Syn.shift E) (Syn.shift W)
    have raw := cutoff_to_atom (Γ := Δ) g p z B (Syn.shift R) (Syn.shift E) (Syn.shift W) (Syn.shift N) j y
      hE hW hR paid hg h
    have read := distance_congr (dirichlet_body_at g p z B T' j y).eqSymm
      (cutoff_body_at g p z B T' j y).eqSymm (.eqRefl _) (.eqRefl _) raw
    simpa [Δ,f,e,k,T,T',C,D,j,y,Syn.shift,subst_scalarAt,sourceMass,pw] using read
  exact weighted_sum_distance f e (massBody g) k (pairT T x) (pairT T x) x C D hd rows

/-- At cutoff E^W and a paid original mesh, the complete finite
prime quadrature approximates the cutoff Dirichlet prefix. -/
theorem finite_strict_right_dirichlet (g : Grid) (p z B : PTm 1) (R E W x : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paid : Γ ⊢[PRAAx] le E (unit (scalarAt p x)))
    (hg : Γ ⊢[PRAAx] gap (scalarAt z x) (scalarAt B x) W)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (h : Γ ⊢[PRAAx] ready g p z B R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(primitiveCost R (scalarAt B x) (pw E W)+cost (scalarAt B x) (pw E W)))
      (nodeDen g x)) :
    Γ ⊢[PRAAx] distanceBounded (dirichletSum g p z B (pw E W) x) (sum (nodeBody g p z B) (panels g (pw E W) x) x)
      (mass g x*((num 8)*scalarAt B x+one)) (sourceMass g.source x*E) := by
  let T := pw E W
  let N := panels g T x
  let S := sourceMass g.source x
  let b := nodeDen g x
  let A := mass g x
  let C := primitiveCost R (scalarAt B x) T+cost (scalarAt B x) T
  have hs : Γ ⊢[PRAAx] le one S := source_mass_positive g.source x
  have hb := positive_product (Γ := Γ) _ _ hs (unit_positive (scalarAt g.gridClock x))
  have hD := positive_product (Γ := Γ) _ _ hs hE
  have first := cutoff_without_endpoints g p z B R E W N x hE hW hR paid hg h
  have last := finite_cutoff_dirichlet g p z B R T N x h cover (mesh_starts_at_one g x zeroOffset)
    (mesh_ends_at_cutoff g T x (pw_one_le hE W))
  have paidRatio : Γ ⊢[PRAAx] le ((A*C)*(S*E)) (A*(S*b)) :=
    le_congr (by dsimp only [C,T]; ipra_ring) (by ipra_ring) (mul_le_mul_right (A*S) gridPaid)
  have second := distance_radius_mono _ _ _ _ A (S*E) hb hD paidRatio last
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [A]; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD first second)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinFiniteDirichlet
