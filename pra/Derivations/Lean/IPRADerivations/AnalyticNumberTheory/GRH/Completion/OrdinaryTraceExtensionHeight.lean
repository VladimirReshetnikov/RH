import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceExtension

/-! # The five ordinary factors preserve the bound on structure constants -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceExtension

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open RationalDeterminantFamily (boundedEntries)
open RationalMetricGraph (TraceOrder tensor_height_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : TraceOrder n} {c : PTm n}

theorem basis_entries (a b : PTm n)
    (cap : Γ ⊢[PRAAx] boundedEntries A.E A.dim A.dim c) :
    Γ ⊢[PRAAx] boundedEntries (tables A a b).E (tables A a b).dim (tables A a b).dim c := by
  have tern := pw_one_le (Γ := Γ) (num_le (a := 1) (b := 3) (by decide)) b
  exact tensor_height_one (RationalNegacyclic.basis_entries (pw two (succ a)))
    (tensor_height_one (RationalCyclotomic.basis_entries two tern)
      (tensor_height_one (RationalCyclotomic.basis_entries (num 4) (le_refl one))
        (tensor_height_one (RationalCyclotomic.basis_entries (num 6) (le_refl one))
          (tensor_height_one (RationalCyclotomic.basis_entries (num 10) (le_refl one)) cap))))

theorem quadratic_entries (d x y z t a b : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    let T := tables (RationalQuadratic.tables c d x y z t) a b
    Γ ⊢[PRAAx] boundedEntries T.E T.dim T.dim c :=
  basis_entries (A := RationalQuadratic.tables c d x y z t) a b (RationalQuadratic.basis_entries hc)

#print axioms basis_entries
#print axioms quadratic_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceExtension
