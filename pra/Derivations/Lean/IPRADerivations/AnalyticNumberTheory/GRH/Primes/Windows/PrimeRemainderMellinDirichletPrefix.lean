import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinCutoffKernel

/-! The original finite prime Mellin quadrature is compared directly
with the cutoff Dirichlet prefix and its explicit upper correction. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinDirichletPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderMellinActivePrimitive (primitive primitiveCost)
open PrimeRemainderMellinCutoffKernel (cutoffKernel cost centered_cutoff)
open PrimeRemainderMellinPrimePrimitive
  (ready subst_ready massBody mass mass_at primitiveColumn primitiveBody primitive_body_at primitiveSum
    prime_quadrature_against_primitives)
open PrimeRemainderMellinPrimeRows (primeRow sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeRemainderMellinWeightedFold (weightedTerms weighted_sum_distance)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

def cutoffColumn (g : Grid) (p z B : PTm 1) (T j x : PTm n) : PTm n :=
  qmul (primeRow g.source (succ j) x)
    (cutoffKernel (scalarAt p x) (scalarAt z x) (scalarAt B x) (succ j) (nodeDen g x) T)

def cutoffBody (g : Grid) (p z B : PTm 1) : PTm 2 :=
  cutoffColumn g p z B (fstT (var 1)) (var 0) (sndT (var 1))

private theorem cutoff_body_at (g : Grid) (p z B : PTm 1) (T j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (cutoffBody g p z B) j (pairT T x) ≐ cutoffColumn g p z B T j x := by
  have nested :
      Syn.subst ![j,pairT T x] (Syn.subst ![succ (var 0),sndT (var 1)] (arithmeticCoefficient g.source)) =
        Syn.subst ![succ j,sndT (pairT T x)] (arithmeticCoefficient g.source) := by
    simp only [Syn.subst_subst]
    congr 1
    funext i
    fin_cases i <;> simp
  have e : inst2 (cutoffBody g p z B) j (pairT T x) =
      cutoffColumn g p z B (fstT (pairT T x)) j (sndT (pairT T x)) := by
    simp [inst2,cutoffBody,cutoffColumn,cutoffKernel,PrimeRemainderMellinCutoffKernel.mask,
      PrimeRemainderMellinDirichletAtom.endpoint,PrimeRemainderMellinDirichletAtom.atom,
      PrimeRemainderMellinHinge.paired,GaussianEulerPowerIncrement.point,nodeDen,primeRow,sourceMass,subst_scalarAt,nested]
  rw [e]
  ipra_congr (cutoffColumn g p z B (var 0) (var 1) (var 2) : PTm 3) with
    [fst_pair T x,.eqRefl j,snd_pair T x] using [cutoffColumn,cutoffKernel,PrimeRemainderMellinCutoffKernel.mask,
      PrimeRemainderMellinDirichletAtom.endpoint,PrimeRemainderMellinDirichletAtom.atom,
      PrimeRemainderMellinHinge.paired,GaussianEulerPowerIncrement.point,primeRow,sourceMass,nodeDen,subst_scalarAt]

def cutoffSum (g : Grid) (p z B : PTm 1) (T x : PTm n) : PTm n :=
  sum (cutoffBody g p z B) (scalarAt g.source.cutoff x) (pairT T x)

def panels (g : Grid) (T x : PTm n) : PTm n := pred T*nodeDen g x

theorem mesh_starts_at_one (g : Grid) (x : PTm n)
    (h : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) :
    Γ ⊢[PRAAx] nodeNum g zero x ≐ nodeDen g x :=
  (congrAdd (.eqRefl _) ((congrAdd h (.eqRefl zero)).eqTrans (add_zero zero))).eqTrans (add_zero _)

theorem mesh_ends_at_cutoff (g : Grid) (T x : PTm n) (h : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] nodeDen g x+panels g T x ≐ T*nodeDen g x := by
  let b := nodeDen g x
  have eq : Γ ⊢[PRAAx] b+pred T*b ≐ succ (pred T)*b := by ipra_ring
  exact eq.eqTrans (congrMul (Common.pos_of_one_le h).eqSymm (.eqRefl _))

private theorem estimated_column (g : Grid) (p z B : PTm 1) (R T N j x : PTm n)
    (h : Γ ⊢[PRAAx] ready g p z B R T N x)
    (start : Γ ⊢[PRAAx] nodeNum g zero x ≐ nodeDen g x)
    (last : Γ ⊢[PRAAx] nodeDen g x+N ≐ T*nodeDen g x) :
    Γ ⊢[PRAAx] distanceBounded (primitiveColumn g p z B N j x) (cutoffColumn g p z B T j x)
      (inst2 (massBody g) j x*cost (scalarAt B x) T) (sourceMass g.source x*unit (scalarAt p x)) := by
  let m := succ j
  let a := nodeNum g zero x
  let b := nodeDen g x
  let Z := scalarAt z x
  let D := scalarAt B x
  let P := scalarAt p x
  let S := sourceMass g.source x
  let A := m*inst2 (arithmeticCoefficient g.source) m x
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have hs : Γ ⊢[PRAAx] le one S := source_mass_positive g.source x
  have align : Γ ⊢[PRAAx] primitive P Z D m a b N ≐ primitive P Z D m b b N := by
    ipra_congr (primitive (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7) with
      [.eqRefl P,.eqRefl Z,.eqRefl D,.eqRefl m,start,.eqRefl b,.eqRefl N] using
      [primitive,PrimeRemainderMellinActivePrimitive.offset,PrimeRemainderMellinHinge.pairedPrimitive,
        PrimeRemainderMellinHinge.paired,PrimeRemainderMellinPowerSum.primitiveDiff,PrimeRemainderMellinPowerSum.boundary,
        GaussianEulerPowerIncrement.point]
  have raw := centered_cutoff P Z D m b N T (Common.one_le_succ _) hb last h.andE₁ h.andE₂.andE₁
  have obs := distance_mul_left hs (unit_positive P) (radius_bounded A S hs) raw
  rw [mass_at]
  exact distance_congr (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) align.eqSymm)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) obs

/-- The original finite quadrature on the mesh from one to T agrees
with the corrected Dirichlet prefix at a single paid dyadic error. -/
theorem finite_cutoff_dirichlet (g : Grid) (p z B : PTm 1) (R T N x : PTm n)
    (h : Γ ⊢[PRAAx] ready g p z B R T N x) (cover : Γ ⊢[PRAAx] covers g N x)
    (start : Γ ⊢[PRAAx] nodeNum g zero x ≐ nodeDen g x)
    (last : Γ ⊢[PRAAx] nodeDen g x+N ≐ T*nodeDen g x) :
    Γ ⊢[PRAAx] distanceBounded (cutoffSum g p z B T x) (sum (nodeBody g p z B) N x)
      (mass g x*(primitiveCost R (scalarAt B x) T+cost (scalarAt B x) T))
      (sourceMass g.source x*nodeDen g x) := by
  let f := primitiveBody g p z B
  let e := cutoffBody g p z B
  let k := scalarAt g.source.cutoff x
  let C := cost (scalarAt B x) T
  let S := sourceMass g.source x
  let U := unit (scalarAt p x)
  let b := nodeDen g x
  let D := S*U
  have hs : Γ ⊢[PRAAx] le one S := source_mass_positive g.source x
  have hd : Γ ⊢[PRAAx] le one D := positive_product _ _ hs (unit_positive _)
  have rows : Γ ⊢[PRAAx] weightedTerms f e (massBody g) k (pairT N x) (pairT T x) x C D := by
    unfold weightedTerms
    ipra_enter [live] with [h,start,last] using [subst_ready,subst_scalarAt,nodeNum,nodeDen,
      GaussianCoefficientNameBounds.subst_unit]
    let j : PTm (n+1) := var 0
    let y := Syn.shift x
    let L := Syn.shift N
    let T' := Syn.shift T
    let Δ := lt j (Syn.shift k) :: Γ.map Fm.shift
    have raw := estimated_column g p z B (Syn.shift R) T' L j y h start last
    have equal := distance_congr (primitive_body_at g p z B L j y).eqSymm
      (cutoff_body_at g p z B T' j y).eqSymm (.eqRefl _) (.eqRefl _) raw
    simpa [Δ,f,e,k,C,D,S,U,L,T',y,j,Syn.shift,subst_scalarAt,cost,sourceMass,nodeDen] using equal
  have bound := weighted_sum_distance f e (massBody g) k (pairT N x) (pairT T x) x C D hd rows
  have grow : Γ ⊢[PRAAx] le b U := GaussianExponentialReference.unit_monotone
    (le_trans (le_add_right _ _) h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂)
  have hb : Γ ⊢[PRAAx] le one (S*b) := positive_product _ _ hs (unit_positive _)
  have atMesh := GaussianRationalDistanceOrder.distance_radius_mono_den hb (mul_le_mul_left S grow) bound
  have switched := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ hb atMesh
  have quad := prime_quadrature_against_primitives g p z B R T N x h cover
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (by dsimp only [C,k,mass]; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hb switched quad)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinDirichletPrefix
