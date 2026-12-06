import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedHarmonicHorizon
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalMeshOperandReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPackedPrimeReadback

/-! The configured prime payment holds for an arbitrary object-language
vertex, using the exact original source and finite transform observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedPackedPrime

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (Data harmonicSlope)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open PrimeRemainderDirectTwistedFubini (parameters)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderNamedMeshClock (clock)
open PrimeRemainderRationalMeshOperandReadback (prime_operand_at_mesh)
open PrimeRemainderRationalModelComposition (scaledPrime)
open PrimeRemainderRationalPackedPrimeReadback (lifted_scaled_prime subst_scaledPrime)
open PrimeRemainderRationalPackedRate (packedDenominator packedNumerator)
open PrimeRemainderRationalPackedSource (index liftGrid liftSource liftScalar lifted_last_cutoff scalar_lift_at)
open PrimeRemainderRationalPhysicalEntryFold (physicalDenominator physicalNumerator)
open PrimeRemainderRationalPhysicalRatioPrograms
  (numerator_at denominator_at subst_physicalNumerator subst_physicalDenominator)
open PrimeRemainderRationalScaledMeshPrime (literal_scaled_mesh_prime_against_finite)
open PrimeRemainderSharedHarmonicHorizon (later_harmonic_payments withArithmeticHorizon)
open PrimeRemainderSharedScanSchedule
  (distance_at_chart_denominator sharedCoarseFloor sharedTarget shared_coarse_payments shared_scan_payments)
open PrimeRemainderSharedSourceGuards (configured_source_guards)
open PrimeRemainderSharedSourceStages (stages subst_shared_floor withSourceStages)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteEuler (observedMean weightData)
open PrimeRemainderVariableFiniteEulerName (realRootClock subst_realRootClock)
open SignedGammaLiteralNodeClock (powerClock)
open SignedGammaNamedExponentialRate (cutoff cutoff_positive)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

def guards (data : Data) (Q W demand l L H₀ H : PTm 1) (x j : PTm n) : Fm PTm n :=
  let a := scalarAt data.grid.scale x
  let S := scalarAt data.grid.denominator x
  let q := scalarAt data.arithmetic.modulus x
  let d := scalarAt data.arithmetic.twist x
  let Q₀ := scalarAt Q x
  let T := scalarAt data.grid.order x
  let A := pw a (num 3)
  le one a ⋏ le one S ⋏ le one Q₀ ⋏ le j T ⋏ le one q ⋏ Primes.prime d ⋏ par d ≐ one ⋏ gcd q d ≐ one ⋏
    le (mesh (scalarAt l x)*succ S) (scalarAt L x) ⋏
    le (sharedCoarseFloor A Q₀ T (scalarAt W x) (scalarAt demand x)) S ⋏ le (scalarAt H₀ x) (scalarAt H x)

def paidDistance (data : Data) (Q W demand u pMin fMin LMin H l L τ : PTm 1)
    (x j : PTm n) : Fm PTm n :=
  let s := stages data Q W demand u pMin fMin LMin
  let g := withArithmeticHorizon (withSourceStages data Q W demand u pMin fMin LMin) H
  let a := scalarAt data.grid.scale x
  let Q₀ := scalarAt Q x
  let T := scalarAt data.grid.order x
  let q := scalarAt data.arithmetic.modulus x
  let d := scalarAt data.arithmetic.twist x
  let X := scalarAt (lastCutoff g.grid (pred g.horizon)) x
  let p := scalarAt s.log x
  let f := scalarAt s.rootFloor x
  let U := physicalNumerator g.grid x Q₀ (scalarAt l x) (scalarAt L x) (scalarAt τ x) j
  let V := physicalDenominator g.grid x Q₀ (scalarAt l x) (scalarAt L x) (scalarAt τ x) j
  let b := meshBase a Q₀
  let m := meshIncrement a one Q₀ j
  let E := observedMean q d (p+num 552) p (realRootClock X f p b m) b m X
  distanceBounded (scaledPrime g x (radiusPoint U V))
    (qmul (radiusPoint b m) (qmul (radiusPoint b (b+m)) E)) one (pw Q₀ (succ T))

private theorem subst_scalarAt (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem subst_guards (σ : Fin n → PTm m) (data : Data) (Q W demand l L H₀ H : PTm 1) (x j : PTm n) :
    (guards data Q W demand l L H₀ H x j).subst σ =
      guards data Q W demand l L H₀ H (Syn.subst σ x) (Syn.subst σ j) := by
  simp only [guards,Fm.subst_and,Fm.subst_eq,subst_le,subst_prime,subst_gcd',subst_scalarAt,
    subst_shared_floor,mesh,GammaEulerConstantName.subst_mesh,GaussianHarmonicLogarithmName.subst_clock,
    PTm.subst_num,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul,pw,par,subst_ap1,subst_ap2]

private theorem subst_paidDistance (σ : Fin n → PTm m) (data : Data)
    (Q W demand u pMin fMin LMin H l L τ : PTm 1) (x j : PTm n) :
    (paidDistance data Q W demand u pMin fMin LMin H l L τ x j).subst σ =
      paidDistance data Q W demand u pMin fMin LMin H l L τ (Syn.subst σ x) (Syn.subst σ j) := by
  simp only [paidDistance,subst_distanceBounded,subst_scaledPrime,subst_radiusPoint,subst_qmul,
    subst_physicalNumerator,subst_physicalDenominator,subst_scalarAt,meshBase,meshIncrement,
    observedMean,meanFactor,LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi,subst_sum,
    GaussianRationalReciprocal.subst_reciprocal,StandardGaussianFiniteFolds.naturalPoint,
    GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,
    parameters,weightData,subst_pairT,subst_realRootClock,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,
    PTm.subst_num,PTm.subst_zero,pw,subst_ap2,one]

private theorem paid_at_packed (data : Data) (Q W demand u pMin fMin LMin H l L τ : PTm 1) (y : PTm n)
    (h : Γ ⊢[PRAAx] guards data Q W demand l L (stages data Q W demand u pMin fMin LMin).arithmeticHorizon H (sndT y) (fstT y)) :
    Γ ⊢[PRAAx] paidDistance data Q W demand u pMin fMin LMin H l L τ (sndT y) (fstT y) := by
  let x := sndT y
  let j := fstT y
  let s := stages data Q W demand u pMin fMin LMin
  let g := withArithmeticHorizon (withSourceStages data Q W demand u pMin fMin LMin) H
  let G := liftSource g
  let a := scalarAt data.grid.scale x
  let S := scalarAt data.grid.denominator x
  let Q₀ := scalarAt Q x
  let T := scalarAt data.grid.order x
  let A := pw a (num 3)
  let D := pw Q₀ (succ T)
  let q := scalarAt data.arithmetic.modulus x
  let d := scalarAt data.arithmetic.twist x
  let X := scalarAt (lastCutoff g.grid (pred g.horizon)) x
  let p := scalarAt s.log x
  let f := scalarAt s.rootFloor x
  let l₀ := scalarAt l x
  let M := mesh l₀
  let L₀ := scalarAt L x
  let r := scalarAt τ x
  let Z := harmonicSlope a S M L₀
  let k := cutoff Z (clock S a Q₀ (succ T) r+powerClock Z (succ T) r)
  let U := physicalNumerator g.grid x Q₀ l₀ L₀ r j
  let V := physicalDenominator g.grid x Q₀ l₀ L₀ r j
  let U₀ := packedNumerator g.grid Q l L τ
  let V₀ := packedDenominator g.grid Q l L τ
  let target := sharedTarget A (scalarAt W x) D (scalarAt demand x)
  have ha : Γ ⊢[PRAAx] le one a := h.andE₁
  have hS : Γ ⊢[PRAAx] le one S := h.andE₂.andE₁
  have hQ : Γ ⊢[PRAAx] le one Q₀ := h.andE₂.andE₂.andE₁
  have hsrc := h.andE₂.andE₂.andE₂
  have coprime := hsrc.andE₂.andE₂.andE₂.andE₂.andE₁
  have node := hsrc.andE₂.andE₂.andE₂.andE₂.andE₂
  have hM : Γ ⊢[PRAAx] le one M := GammaEulerConstantName.mesh_positive _
  have hk : Γ ⊢[PRAAx] le one k := cutoff_positive _ _
  have idx : scalarAt index y = j := by
    simp only [index,scalarAt,subst_fstT,Syn.subst_var,j]
  have eU : scalarAt U₀ y = U := by
    change scalarAt (packedNumerator g.grid Q l L τ) y = U
    rw [packedNumerator,numerator_at]
    simp only [U,physicalNumerator,liftGrid,scalar_lift_at,idx,Q₀,l₀,L₀,r,x]
  have eV : scalarAt V₀ y = V := by
    change scalarAt (packedDenominator g.grid Q l L τ) y = V
    rw [packedDenominator,denominator_at]
    simp only [V,physicalDenominator,liftGrid,scalar_lift_at,idx,Q₀,l₀,L₀,r,x]
  have eA : scalarAt G.grid.scale y = a := scalar_lift_at data.grid.scale y
  have eS : scalarAt G.grid.denominator y = S := scalar_lift_at data.grid.denominator y
  have eN : scalarAt G.horizon y = scalarAt g.horizon x := scalar_lift_at g.horizon y
  have eX : scalarAt (lastCutoff G.grid (pred G.horizon)) y = X := by
    have hp : pred (liftScalar g.horizon) = liftScalar (pred g.horizon) := by
      simp only [liftScalar,PTm.subst_pred]
    change scalarAt (lastCutoff (liftGrid g.grid) (pred (liftScalar g.horizon))) y = X
    rw [hp,lifted_last_cutoff]
    exact scalar_lift_at _ _
  have eCut : scalarAt (lastCutoff G.grid G.horizon) y = scalarAt (lastCutoff g.grid g.horizon) x := by
    change scalarAt (lastCutoff (liftGrid g.grid) (liftScalar g.horizon)) y = _
    rw [lifted_last_cutoff]
    exact scalar_lift_at _ _
  have eMesh : scalarAt G.arithmetic.mesh y = scalarAt g.arithmetic.mesh x := scalar_lift_at _ _
  have eH : scalarAt G.arithmetic.horizon y = scalarAt g.arithmetic.horizon x := scalar_lift_at _ _
  have eqQ : scalarAt G.arithmetic.modulus y = q := scalar_lift_at data.arithmetic.modulus y
  have eqD : scalarAt G.arithmetic.twist y = d := scalar_lift_at data.arithmetic.twist y
  have scan := shared_scan_payments data.grid Q W demand x ha hS hQ
  have coarse := (shared_coarse_payments A Q₀ T (scalarAt W x) (scalarAt demand x) S node.andE₂.andE₁).andE₁
  have stagesPaid := configured_source_guards (Γ := Γ) data Q W demand u pMin fMin LMin x
  have phase := stagesPaid.andE₂.andE₂.andE₂.andE₂
  have harmonic := phase.andE₂.andE₂.andE₂.andE₂
  have paidH := later_harmonic_payments _ _ _ _ _ _ node.andE₂.andE₂ harmonic.andE₂
  have meshRead : scalarAt g.arithmetic.mesh x = GammaEulerConstantName.mesh p := by
    change scalarAt (GammaEulerConstantName.mesh s.log) x = GammaEulerConstantName.mesh p
    exact GammaEulerConstantName.subst_mesh _ _
  have paid := literal_scaled_mesh_prime_against_finite (Γ := Γ) G U₀ V₀ y Q₀ j T M L₀ k p f
    (binaryLength D) target
  simp only [eA,eS,eN,eCut,eX,eMesh,eH,eqQ,eqD,eU,eV] at paid
  have near := paid ha hS scan.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ hQ hsrc.andE₁ hM node.andE₁ hk
    scan.andE₂.andE₂.andE₂.andE₂.andE₁ harmonic.andE₁ (meshRead ▸ .eqRefl _) (.eqRefl U) (.eqRefl V)
    scan.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ scan.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
    scan.andE₂.andE₂.andE₂.andE₁ paidH.andE₂.andE₁ paidH.andE₂.andE₂.andE₁
    coarse phase.andE₂.andE₂.andE₁ hsrc.andE₂.andE₁ hsrc.andE₂.andE₂.andE₁ hsrc.andE₂.andE₂.andE₂.andE₁
    coprime phase.andE₁ phase.andE₂.andE₁
  exact distance_at_chart_denominator Q₀ T _ _ one hQ
    (distance_congr (lifted_scaled_prime g y (radiusPoint U V)) (prime_operand_at_mesh q d a Q₀ j X f p)
      (.eqRefl _) (.eqRefl _) near)

/-- The same original source can be sampled at any iPRA numerical
vertex, including the variable introduced by a bounded universal binder. -/
theorem configured_prime_at_arbitrary_vertex (data : Data) (Q W demand u pMin fMin LMin H l L τ : PTm 1)
    (x j : PTm n)
    (h : Γ ⊢[PRAAx] guards data Q W demand l L (stages data Q W demand u pMin fMin LMin).arithmeticHorizon H x j) :
    Γ ⊢[PRAAx] paidDistance data Q W demand u pMin fMin LMin H l L τ x j := by
  let y := pairT j x
  let H₀ := (stages data Q W demand u pMin fMin LMin).arithmeticHorizon
  let F (a i : PTm 2) := guards data Q W demand l L H₀ H a i ⟶ paidDistance data Q W demand u pMin fMin LMin H l L τ a i
  have read (σ : Fin 2 → PTm n) : (F (var 0) (var 1)).subst σ =
      (guards data Q W demand l L H₀ H (σ 0) (σ 1) ⟶ paidDistance data Q W demand u pMin fMin LMin H l L τ (σ 0) (σ 1)) := by
    simp only [F,Fm.subst_imp,subst_guards,subst_paidDistance,Syn.subst_var]
  have near : Γ ⊢[PRAAx] guards data Q W demand l L (stages data Q W demand u pMin fMin LMin).arithmeticHorizon H (sndT y) (fstT y) ⟶
      paidDistance data Q W demand u pMin fMin LMin H l L τ (sndT y) (fstT y) :=
    .impI (paid_at_packed data Q W demand u pMin fMin LMin H l L τ y .hyp0)
  have transported := Prf.eqSubst (F (var 0) (var 1)) ![sndT y,fstT y] ![x,j]
    (fun idx => by fin_cases idx
                   · exact snd_pair j x
                   · exact fst_pair j x)
    ((read ![sndT y,fstT y]).symm ▸ near)
  exact ((read ![x,j]) ▸ transported).impE h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedPackedPrime
