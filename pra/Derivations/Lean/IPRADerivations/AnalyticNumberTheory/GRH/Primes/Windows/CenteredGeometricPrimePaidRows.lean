import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimePaidVertexGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartRadiusReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChosenMeshSubstitution

/-! Lift the shared, fully paid vertex comparison to the actual projected
rows at the chosen original mesh and arithmetic horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimePaidRows

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeLiteralRows (projectedLiteralRows)
open CenteredGeometricPrimeMoment (Data)
open CenteredGeometricPrimeModelGuard (scaledNormalizer)
open CenteredGeometricPrimePaidVertexGuards (paid_vertex_guards_with_upper_cap)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open CenteredGeometricPrimeUniformRows (VertexGuards projected_rows_at_uniform_chart vertexError)
open GaussianRootSchedule (subst_binaryLength)
open PrimeRemainderCenterName (source)
open PrimeRemainderChartCutoffGrowth (chartCutoff chartStage)
open PrimeRemainderChartProgramReadback
  (subst_chartCutoff subst_chartStage subst_chosenCenterClock subst_uniformCenterCap subst_vertexError)
open PrimeRemainderChartRadiusReadback (subst_coarseFloor subst_fineFloor)
open PrimeRemainderChosenMeshChart (centerClock chart)
open PrimeRemainderChosenMeshSubstitution (subst_selected_chart)
open PrimeRemainderFineMeshRadius (coarseFloor fineFloor)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderMeshChargePayment (chargeTarget)
open PrimeRemainderOriginalCenter (withOriginalCenter)
open PrimeRemainderSharedHarmonicHorizon (withArithmeticHorizon)
open PrimeRemainderSharedScanSchedule (chartPrimePrecision sharedCoarseFloor sharedTarget)
open PrimeRemainderSharedSourceStages (stages subst_shared_floor withSourceStages)
open PrimeRemainderUniformCenterCap (cap)
open SignedGammaComputedMesh (meshPairAt mesh_pair_at_input)
open SignedGammaGeometricRowPayment (nodeCount)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalar_value (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

/-- With the shared source schedule paid, the whole original scaled
sample family reaches the chosen chart with its fixed numerical budget. -/
theorem paid_projected_rows (data : Data) (Q W demand u pMin fMin LMin H l s J : PTm 1) (x : PTm n)
    (hSrc : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt Q x)) :
    let g := withArithmeticHorizon (withSourceStages data Q W demand u pMin fMin LMin) H
    let G := withOriginalCenter g s J
    let st := stages data Q W demand u pMin fMin LMin
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let K := scalarAt data.grid.order x
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let J₀ := scalarAt J x
    let A := pw a (num 3)
    let Q₀ := scalarAt Q x
    let D := pw Q₀ (succ K)
    let C := chart q d J₀ a one Q₀ K
    let B := vertexError q d J₀ a K one
    let P := meshPairAt G.grid G.horizon (sourcePos G) (sourceNeg G) x Q₀ (scalarAt l x)
    (Γ ⊢[PRAAx] le (cap q d J₀) (scalarAt W x)) →
    (scalarAt s x = centerClock q J₀ a Q₀ K) →
    (scalarAt u x = chartStage q a Q₀ K) →
    (Γ ⊢[PRAAx] le A Q₀) →
    (Γ ⊢[PRAAx] le (coarseFloor q d J₀ one) A) →
    (Γ ⊢[PRAAx] le (fineFloor q d J₀ K) Q₀) →
    (Γ ⊢[PRAAx] le (chartCutoff q a Q₀ K) (scalarAt demand x)) →
    (Γ ⊢[PRAAx] le (sharedCoarseFloor A Q₀ K (scalarAt W x) (scalarAt demand x)) S) →
    (Γ ⊢[PRAAx] le (scalarAt st.arithmeticHorizon x) (scalarAt H x)) →
    (Γ ⊢[PRAAx] projectedLiteralRows G P (scaledNormalizer G x) C Q₀ B D) := by
  intro g G st a S K q d J₀ A Q₀ D C B P hCenterCap readCenter readStage hA hChart hFine hDemand hShared hLater
  let r := succ (chartPrimePrecision A D)
  let T := sharedTarget A (scalarAt W x) D (scalarAt demand x)
  let X := scalarAt (lastCutoff data.grid (pred g.horizon)) x
  let f := scalarAt st.rootFloor x
  let p := scalarAt st.log x
  let j : PTm (n+1) := var 0
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt j (nodeCount G.grid (sh P)) :: Γ.map Fm.shift
  let y := sh x
  refine projected_rows_at_uniform_chart g s J x Q₀ (scalarAt l x) r T X f p (scalarAt u x) one B
    (subst_selected_chart (fun i => var i.succ) g J x Q₀) ?_ ?_
  · have readP : Δ ⊢[PRAAx] fstT (sh P) ≐ y := by
      have read := mesh_pair_at_input (Γ := Γ) G.grid G.horizon (sourcePos G) (sourceNeg G) x Q₀ (scalarAt l x)
      simpa only [sh,P,y,Syn.shift,Fm.shift,Fm.subst_eq,subst_fstT] using read.shift.wk
    have readK : Δ ⊢[PRAAx] nodeCount G.grid (sh P) ≐ succ (scalarAt data.grid.order y) :=
      congrSucc (Prf.eqCongr G.grid.order (fun _ => readP))
    have hJ : Δ ⊢[PRAAx] le j (scalarAt data.grid.order y) :=
      Order.le_of_lt_succ (lt_congr (.eqRefl _) readK .hyp0)
    have src : Δ ⊢[PRAAx] source (sh q) (sh d) := .andI (Order.shift_one_le hSrc.andE₁).wk
      (.andI (AnalyticNumberTheory.Fermat.prime_shift hSrc.andE₂.andE₁).wk
        (.andI (qc_shift_odd hSrc.andE₂.andE₂.andE₁).wk (Gcd.shift_coprime hSrc.andE₂.andE₂.andE₂).wk))
    have src' : Δ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus y) (scalarAt data.arithmetic.twist y) := by
      simpa only [q,d,y,sh,Syn.shift,subst_scalar_value] using src
    have ha' : Δ ⊢[PRAAx] le one (scalarAt data.grid.scale y) := by
      simpa only [y,sh,Syn.shift,subst_scalar_value] using (Order.shift_one_le ha).wk
    have hS' : Δ ⊢[PRAAx] le one (scalarAt data.grid.denominator y) := by
      simpa only [y,sh,Syn.shift,subst_scalar_value] using (Order.shift_one_le hS).wk
    have hQ' : Δ ⊢[PRAAx] le one (scalarAt Q y) := by
      simpa only [y,sh,Syn.shift,subst_scalar_value] using (Order.shift_one_le hQ).wk
    have hCenterCap' : Δ ⊢[PRAAx] le
        (cap (scalarAt data.arithmetic.modulus y) (scalarAt data.arithmetic.twist y) (scalarAt J y)) (scalarAt W y) := by
      simpa only [q,d,J₀,y,sh,Syn.shift,subst_scalar_value,subst_uniformCenterCap] using (Order.shift_le hCenterCap).wk
    have readCenter' : scalarAt s y = centerClock (scalarAt data.arithmetic.modulus y)
        (scalarAt J y) (scalarAt data.grid.scale y) (scalarAt Q y) (scalarAt data.grid.order y) := by
      simpa only [q,J₀,a,Q₀,K,y,sh,Syn.shift,subst_scalar_value,subst_chosenCenterClock] using congrArg sh readCenter
    have readStage' : scalarAt u y = chartStage (scalarAt data.arithmetic.modulus y)
        (scalarAt data.grid.scale y) (scalarAt Q y) (scalarAt data.grid.order y) := by
      simpa only [q,a,Q₀,K,y,sh,Syn.shift,subst_scalar_value,subst_chartStage] using congrArg sh readStage
    have cubic : Δ ⊢[PRAAx] le (pw (scalarAt data.grid.scale y) (num 3)) (scalarAt Q y) := by
      simpa only [A,a,Q₀,y,sh,Syn.shift,subst_scalar_value,subst_ap2,PTm.subst_num] using (Order.shift_le hA).wk
    have coarse : Δ ⊢[PRAAx] le (coarseFloor (scalarAt data.arithmetic.modulus y)
        (scalarAt data.arithmetic.twist y) (scalarAt J y) one) (pw (scalarAt data.grid.scale y) (num 3)) := by
      simpa only [q,d,J₀,A,a,y,sh,Syn.shift,subst_scalar_value,subst_coarseFloor,subst_ap2,
        PTm.subst_num,one,PTm.subst_zero,PTm.subst_succ] using (Order.shift_le hChart).wk
    have fine : Δ ⊢[PRAAx] le (fineFloor (scalarAt data.arithmetic.modulus y)
        (scalarAt data.arithmetic.twist y) (scalarAt J y) (scalarAt data.grid.order y)) (scalarAt Q y) := by
      simpa only [q,d,J₀,K,Q₀,y,sh,Syn.shift,subst_scalar_value,subst_fineFloor] using (Order.shift_le hFine).wk
    have cut : Δ ⊢[PRAAx] le (chartCutoff (scalarAt data.arithmetic.modulus y)
        (scalarAt data.grid.scale y) (scalarAt Q y) (scalarAt data.grid.order y)) (scalarAt demand y) := by
      simpa only [q,a,Q₀,K,y,sh,Syn.shift,subst_scalar_value,subst_chartCutoff] using (Order.shift_le hDemand).wk
    have shared : Δ ⊢[PRAAx] le (sharedCoarseFloor (pw (scalarAt data.grid.scale y) (num 3))
        (scalarAt Q y) (scalarAt data.grid.order y) (scalarAt W y) (scalarAt demand y))
        (scalarAt data.grid.denominator y) := by
      simpa only [A,a,Q₀,K,S,y,sh,Syn.shift,subst_scalar_value,subst_shared_floor,subst_ap2,PTm.subst_num]
        using (Order.shift_le hShared).wk
    have later : Δ ⊢[PRAAx] le (scalarAt st.arithmeticHorizon y) (scalarAt H y) := by
      simpa only [y,sh,Syn.shift,subst_scalar_value] using (Order.shift_le hLater).wk
    have paid := paid_vertex_guards_with_upper_cap data Q W demand u pMin fMin LMin H l s J y j src' ha' hS' hQ' hJ
      hCenterCap' readCenter' readStage' cubic coarse fine cut shared later
    let A' := pw (scalarAt data.grid.scale y) (num 3)
    let D' := pw (scalarAt Q y) (succ (scalarAt data.grid.order y))
    have readScalar (f' : PTm 1) : sh (scalarAt f' x) = scalarAt f' y :=
      subst_scalar_value (fun i => var i.succ) f' x
    have readR : sh r = succ (chartPrimePrecision A' D') := by
      simp only [r,A',D',A,D,a,Q₀,K,y,sh,Syn.shift,chartPrimePrecision,subst_binaryLength,
        subst_scalar_value,subst_ap2,PTm.subst_add,PTm.subst_num,PTm.subst_succ]
    have readT : sh T = sharedTarget A' (scalarAt W y) D' (scalarAt demand y) := by
      simp only [T,A',D',A,D,a,Q₀,K,y,sh,Syn.shift,sharedTarget,chargeTarget,
        subst_scalar_value,subst_ap2,PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ]
    change VertexGuards Δ g s J y (sh Q₀) (sh (scalarAt l x)) (sh r) (sh T) j (sh X) (sh f) (sh p)
      (sh (scalarAt u x)) (sh one)
    rw [show sh Q₀ = scalarAt Q y from readScalar Q, readScalar l, readR, readT,
      show sh X = scalarAt (lastCutoff data.grid (pred g.horizon)) y from readScalar _,
      show sh f = scalarAt st.rootFloor y from readScalar _, show sh p = scalarAt st.log y from readScalar _,
      readScalar u, show sh one = one from by simp only [sh,Syn.shift,one,PTm.subst_zero,PTm.subst_succ]]
    exact paid
  · have errorRead : sh B = vertexError (scalarAt data.arithmetic.modulus y) (scalarAt data.arithmetic.twist y)
        (scalarAt J y) (scalarAt data.grid.scale y) (scalarAt data.grid.order y) (sh one) := by
      simp only [B,q,d,J₀,a,K,y,sh,Syn.shift,subst_vertexError,subst_scalar_value]
    change Δ ⊢[PRAAx] le (vertexError (scalarAt data.arithmetic.modulus y) (scalarAt data.arithmetic.twist y)
      (scalarAt J y) (scalarAt data.grid.scale y) (scalarAt data.grid.order y) (sh one)) (sh B)
    rw [errorRead]
    exact le_refl _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimePaidRows
