import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelCoefficientInteger
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalConstantSource

/-! # Uniform source precision for a regular projector column

A scaled coefficient is an integer of absolute value at most the
group order N. One pure trace estimate at precision N D pays for
the mixed trace checks of all entries at precision D. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total total_pos subst_args subst_total)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalProjectedEnergy.Regular (central centralKernel subst_central subst_centralKernel
  symmetric_of_central kernel_coefficient_bound scaled_coefficient_height)
open TerminalGeneratorHankel (close subst_close)
open TerminalGeneratorProjection (source subst_source constant_source)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {c : PTm 2} {q p d f t w A m E D H C N : PTm n}

def columnSources (A m D H C N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ source (Syn.shift A) (Syn.shift m) (Syn.shift D)
    (Syn.shift H) (cell (Syn.shift C) (var 0) zero))

ipra_subst columnSources [Syn.subst_shift,Syn.shift_subst,subst_source,subst_cell]

theorem source_at (h : Γ ⊢[PRAAx] columnSources A m D H C N) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] source A m D H (cell C t zero) := by
  ipra_elim h at t with [ht] using [columnSources,subst_source,subst_cell]

theorem kernel_sources (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (pr : Γ ⊢[PRAAx] idempotent (centralKernel c (total q p d f) (args q p d f) w) (total q p d f))
    (hd : Γ ⊢[PRAAx] lt two D) (cost : Γ ⊢[PRAAx] le (total q p d f*D) E)
    (cap : Γ ⊢[PRAAx] le (total q p d f) H) (h : Γ ⊢[PRAAx] close A m E) :
    let N := total q p d f
    Γ ⊢[PRAAx] columnSources A m D H (column c m N w) N := by
  have he := le_trans (Common.one_le_mul _ _ (total_pos d f hq hp)
    (le_trans Common.one_le_two (le_of_lt hd))) cost
  dsimp only [columnSources]
  ipra_enter [ht] with [hq,hp,hc,pr,hd,cost,cap,h,he] using [subst_total,subst_args,subst_column,
    subst_central,subst_centralKernel,subst_idempotent,subst_close]
  have sym := symmetric_of_central hq hp hc pr
  have z := scaled_coefficient_height hq hp hc pr sym ht
  have b := kernel_coefficient_bound hq hp pr sym ht
  ipra_rw [column_at c _ _ ht] using [subst_source]
  exact constant_source he hd (le_trans (mul_le_mul_right _ z) cost) h (bounded_radius_mono_one cap b)

#print axioms source_at
#print axioms kernel_sources

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
