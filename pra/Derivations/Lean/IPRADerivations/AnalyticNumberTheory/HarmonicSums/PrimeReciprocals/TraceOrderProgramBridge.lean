import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConductorField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticCertificate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticHeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.OrderProgramNatEulerBridge

/-! # Bridging `TraceOrder`, `IndexData`, `SplitField`, and `Conductor` to `OrderProgram`

Connects the concrete number-field order constructors in
`Analysis/LinearAlgebra/Gram/` directly to `RationalIntegralRepresentation.OrderProgram`
and `OrderProgramNatEulerBridge`:

1. `traceToOrderProgram`, `orderData_of_traceIndexData`, `orderData_of_splitField`,
   and `traceToOrderProgram_mem_orderData`.
2. `quadraticCertificate_orderData` for quadratic discriminants `d + 1 = 4c`
   (constructed solely from the four-square witness `RationalQuadratic.certificate c d`).
3. `conductor_exists_cyclotomicOrderProgram` producing a cyclotomic `OrderProgram`
   of degree `phi q` together with `SplitField` data at every prime `p₀` from any
   `DescendingPrimeFactors.Conductor D x q`.
4. Direct `natEulerTable` and quadratic-twist bridges driven by `TraceOrder` / `IndexData`:
   `traceIndexData_kernel_natEuler_lower`,
   `quadTwist_singleWindow_of_conductorFrob`, and
   `quadTwist_geomShell_of_traceFrob`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData RowGenerator SplitField standard_unit)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.WeightedSelection (denominator weight selected)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow (width layer layerInput)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Package a `TraceOrder` and entry bound `c` as an `OrderProgram`. -/
def traceToOrderProgram (A : TraceOrder 1) (c : PTm 1) : OrderProgram :=
  ⟨A.E, A.a, A.dim, c⟩

/-- Extract `orderData` directly from `TraceOrder.IndexData`. -/
theorem orderData_of_traceIndexData {A : TraceOrder n} {c : PTm n}
    (h : IndexData Γ A c) :
    Γ ⊢[PRAAx] orderData A.E A.a A.dim c := by
  unfold orderData
  exact .andI h.field (.andI h.valid.andE₂.andE₂.andE₁ (.andI h.unit (.andI h.entries h.valid.andE₁)))

/-- Extract `orderData` (at entry bound `1`) directly from `TraceOrder.SplitField`. -/
theorem orderData_of_splitField {q₀ M : PTm n} {A : TraceOrder n} {G : RowGenerator n}
    (f : SplitField Γ q₀ M A G) :
    Γ ⊢[PRAAx] orderData A.E A.a A.dim one := by
  unfold orderData
  exact .andI f.field
    (.andI f.generator.valid.andE₂.andE₂.andE₁
      (.andI f.unit (.andI f.entries f.generator.valid.andE₁)))

/-- Lift `Supported (theory D x) (IndexData · A c)` to `orderData ∈ theory D x`. -/
theorem traceToOrderProgram_mem_orderData {D : PRAModel} {x : D.V}
    {A : TraceOrder 1} {c : PTm 1}
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c)) :
    orderData (traceToOrderProgram A c).E (traceToOrderProgram A c).e
      (traceToOrderProgram A c).d (traceToOrderProgram A c).D ∈ theory D x := by
  obtain ⟨Γ, uses, data⟩ := h.obtain_context
  exact of_derivation uses (orderData_of_traceIndexData data)

/-- Any quadratic discriminant `d + 1 = 4c` produces a valid `orderData` record of
dimension `2` and entry bound `c` via `RationalQuadratic.certificate c d`. -/
theorem quadraticCertificate_orderData {c d : PTm n}
    (disc : Γ ⊢[PRAAx] d + one ≐ two * two * c) :
    let A := RationalQuadratic.certificate c d
    Γ ⊢[PRAAx] orderData A.E A.a two c := by
  intro A
  have hc : Γ ⊢[PRAAx] le one c :=
    OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) disc (le_add_left one d))
  have hv : Γ ⊢[PRAAx] A.valid := RationalQuadratic.certificate_valid disc
  have hf : Γ ⊢[PRAAx] A.field := RationalQuadratic.certificate_field disc
  have hu : Γ ⊢[PRAAx] RationalIntegralBlocks.integerRect A.a two one :=
    standard_unit (A := A) hv.andE₁ rfl
  have he : Γ ⊢[PRAAx] RationalDeterminantFamily.boundedEntries A.E two two c :=
    RationalQuadratic.basis_entries hc
  unfold orderData
  exact .andI hf (.andI hv.andE₂.andE₂.andE₁ (.andI hu (.andI he hv.andE₁)))

/-- Every factored `Conductor D x q` produces a cyclotomic `OrderProgram` of degree
`phi q` with `orderData ∈ theory D x` and `SplitField` data at every prime `p₀`. -/
theorem conductor_exists_cyclotomicOrderProgram {D : PRAModel} {x : D.V} {q : PTm 1}
    (c : DescendingPrimeFactors.Conductor D x q) :
    ∃ (A : TraceOrder 1) (G : RowGenerator 1),
      let p := traceToOrderProgram A one
      orderData p.E p.e p.d p.D ∈ theory D x ∧
      (p.d ≐ phi q) ∈ theory D x ∧
      le p.d (phi q) ∈ theory D x ∧
      Supported (theory D x) (fun Γ => IndexData Γ A one ∧
        ∀ p₀, (Γ ⊢[PRAAx] prime p₀) → SplitField Γ p₀ q A G) := by
  obtain ⟨A, G, build⟩ := c.split_field
  obtain ⟨Γ, uses, data, make⟩ := build.obtain_context
  have f := make two PhiLower.prime_two
  have hdeg : (A.dim ≐ phi q) ∈ theory D x := of_derivation uses f.degree
  have hle : le A.dim (phi q) ∈ theory D x := of_derivation uses f.size
  have hord : orderData A.E A.a A.dim one ∈ theory D x :=
    of_derivation uses (orderData_of_traceIndexData data)
  exact ⟨A, G, hord, hdeg, hle, build⟩

/-- Kernel-level `natEulerTable` Euler lower bound driven directly by
`Supported (theory D x) (IndexData · A c)`. -/
theorem traceIndexData_kernel_natEuler_lower {D : PRAModel} {x : D.V}
    (A : TraceOrder 1) (c : PTm 1) (Sel : PTm 2) {L B N y mult : PTm 1}
    (hidx : Supported (theory D x) (fun Γ => IndexData Γ A c))
    (hL : le two L ∈ theory D x)
    (hN : (two + N ≐ pw two L) ∈ theory D x)
    (hmult : le A.dim mult ∈ theory D x)
    (hsel :
      let p := traceToOrderProgram A c
      ∀ (j m T : PTm 1),
        (m ≐ succ (succ j)) ∈ theory D x →
        prime (succ (succ j)) ∈ theory D x →
        le (two + B) (succ (succ j)) ∈ theory D x →
        PrimeKernel D x p.enlarged.E A.dim m T →
        (kernelDegree p.enlarged.E (RationalMatrixAlgebra.identityMat A.dim) A.dim T m ≐ m) ∈ theory D x →
        selected D x Sel j y) :
    let p := traceToOrderProgram A c
    le (L * pw (denominator natEulerTable N y) mult)
       (lowerCoefficient p.enlarged.e A.dim p.enlarged.D B *
          pw (weight natEulerTable Sel N y) mult) ∈ theory D x :=
  orderProgram_kernel_natEuler_lower (traceToOrderProgram A c) Sel
    (traceToOrderProgram_mem_orderData hidx) hL hN hmult hsel

/-- Single-window quadratic-twist layer bound driven directly by a `TraceOrder` with
`Supported (theory D x) (IndexData · A one)` and a cutoff-independent kernel congruence test. -/
theorem quadTwist_singleWindow_of_conductorFrob {D : PRAModel} {x : D.V}
    (A : TraceOrder 1) {X Y E₀ E₁ M q d B : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) (hE₀₁ : le E₀ E₁ ∈ theory D x)
    (h1M : le (pw two E₁) (succ M) ∈ theory D x) (hMY : le M Y ∈ theory D x)
    (hdoub :
      let p := traceToOrderProgram A one
      let A₁ := lowerCoefficient p.enlarged.e A.dim p.enlarged.D B
      le (two * ((A₁ * pw two (phi q)) * (A₁ * pw two (phi q)) *
          modOneMertensConst q * modOneMertensConst q * E₀ * quadTwistMertensConst q d * E₀))
        E₁ ∈ theory D x)
    (hidx : Supported (theory D x) (fun Γ => IndexData Γ A one))
    (hdeg : le A.dim (phi q) ∈ theory D x)
    (hrem :
      let p := traceToOrderProgram A one
      ∀ m T, prime m ∈ theory D x → le (two + B) m ∈ theory D x →
        PrimeKernel D x p.enlarged.E A.dim m T →
        (kernelDegree p.enlarged.E (RationalMatrixAlgebra.identityMat A.dim) A.dim T m ≐ m) ∈ theory D x →
        (rem m q ≐ rem one q) ∈ theory D x) :
    le (pw two (monus (pw two (pred E₀)) one * E₀ * width X Y M))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x :=
  quadTwist_singleWindow_of_cyclotomicKernel (traceToOrderProgram A one)
    hx hxy hq hd hodd hcop hE₀ hE₀₁ h1M hMY hdoub
    (traceToOrderProgram_mem_orderData hidx) hdeg hrem

/-- Geometric-shell quadratic-twist layer bound driven directly by two `TraceOrder`s
with `IndexData` and cutoff-independent Frobenius splitting hypotheses. -/
theorem quadTwist_geomShell_of_traceFrob {D : PRAModel} {x : D.V}
    (A_H A_S : TraceOrder 1) (c_H c_S : PTm 1) {X Y E₀ S q d B_H B_S : PTm 1}
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hq : le one q ∈ theory D x) (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x) (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hdB : le d (succ B_S) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x)
    (hidx_H : Supported (theory D x) (fun Γ => IndexData Γ A_H c_H))
    (hidx_S : Supported (theory D x) (fun Γ => IndexData Γ A_S c_S))
    (hdeg_H : le A_H.dim (phi q) ∈ theory D x)
    (hdeg_S : le A_S.dim (two * phi q) ∈ theory D x)
    (hSY :
      let p_H := traceToOrderProgram A_H c_H
      let p_S := traceToOrderProgram A_S c_S
      let A₀ := lowerCoefficient p_S.enlarged.e A_S.dim p_S.enlarged.D B_S
      let A₁ := lowerCoefficient p_H.enlarged.e A_H.dim p_H.enlarged.D B_H * pw two (phi q)
      let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
      le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x)
    (frob_H :
      let p_H := traceToOrderProgram A_H c_H
      ∀ m T, prime m ∈ theory D x → le (two + B_H) m ∈ theory D x →
        PrimeKernel D x p_H.enlarged.E A_H.dim m T →
        (kernelDegree p_H.enlarged.E (RationalMatrixAlgebra.identityMat A_H.dim) A_H.dim T m ≐ m) ∈ theory D x →
        (rem m q ≐ rem one q) ∈ theory D x)
    (frob_S :
      let p_S := traceToOrderProgram A_S c_S
      ∀ m T, prime m ∈ theory D x → le (two + B_S) m ∈ theory D x →
        PrimeKernel D x p_S.enlarged.E A_S.dim m T →
        (kernelDegree p_S.enlarged.E (RationalMatrixAlgebra.identityMat A_S.dim) A_S.dim T m ≐ m) ∈ theory D x →
        (rem m q ≐ rem one q) ∈ theory D x ∧ (rb d m ≐ one) ∈ theory D x) :
    let p_H := traceToOrderProgram A_H c_H
    let p_S := traceToOrderProgram A_S c_S
    let A₀ := lowerCoefficient p_S.enlarged.e A_S.dim p_S.enlarged.D B_S
    let A₁ := lowerCoefficient p_H.enlarged.e A_H.dim p_H.enlarged.D B_H * pw two (phi q)
    le (pw two (geomShellGainSum X Y E₀
          (autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)) S))
       (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x :=
  quadTwist_geomShell_of_frobSplitting
    (traceToOrderProgram A_H c_H) (traceToOrderProgram A_S c_S)
    hx hxy hq hd hodd hcop hdB hE₀
    (traceToOrderProgram_mem_orderData hidx_H)
    (traceToOrderProgram_mem_orderData hidx_S)
    hdeg_H hdeg_S hSY frob_H frob_S

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
