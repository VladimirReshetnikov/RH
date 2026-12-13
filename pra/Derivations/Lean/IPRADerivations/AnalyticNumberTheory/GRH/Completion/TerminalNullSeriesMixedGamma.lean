import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedColumn

/-! Only degrees divisible by p^e remain in the local test for the
actual gamma coefficient. A single column collects all sites. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open RationalPolynomialProductGaussianEmbedding (contribution subst_contribution contribution_body_at)
open RationalPolynomialPowers (power subst_power)
open RationalFiniteFubini (rowFirst columnFirst column subst_column row_sum_at)
open GaussianRationalFubini (row_body_at column_body_at row_entry column_entry)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def pureColumns (p e N X Y h k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ k)) ⟶ dvd (pw (Syn.shift p) (Syn.shift e)) (var 0) ⟶
    clears (Syn.shift p) one (degreeColumn (Syn.shift p) (Syn.shift e) (Syn.shift N)
      (Syn.shift X) (Syn.shift Y) (Syn.shift h) (Syn.shift k) (var 0)))
ipra_subst pureColumns [Syn.subst_shift,Syn.shift_subst]

theorem covers_column (p e N X Y h k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integralVariables p N X h)
    (hy : Γ ⊢[PRAAx] integralVariables p N Y h) (hk : Γ ⊢[PRAAx] le k N)
    (pure : Γ ⊢[PRAAx] pureColumns p e N X Y h k) :
    Γ ⊢[PRAAx] clears p one (degreeColumn p e N X Y h k d) := by
  ipra_cases (lt_or_le k d) as [late,early] with [hp,hx,hy,hk,pure]
  · exact mixed_column _ _ _ _ _ _ _ _ hp hx hy hk (.orI₁ late)
  ipra_cases (eq_or_ne (rem d (pw p e)) zero) as [ok,bad] with [hp,hx,hy,hk,pure,early]
  · have hi := Common.lt_succ_of_le early
    ipra_elim pure at d with [hi,ok] using [pureColumns,subst_clears,subst_degreeColumn]
  exact mixed_column _ _ _ _ _ _ _ _ hp hx hy hk (.orI₂ bad)

theorem gamma_clears (p e N X Y h k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integralVariables p N X h)
    (hy : Γ ⊢[PRAAx] integralVariables p N Y h) (hk : Γ ⊢[PRAAx] lt k (succ N))
    (pure : Γ ⊢[PRAAx] pureColumns p e N X Y h k) :
    Γ ⊢[PRAAx] clears p one (entry (gammaTable p e N X Y h) k) := by
  refine clears_congr (gamma_columns _ _ _ _ _ _ _ hk) (clears_sum _ _ _ _ _ hp ?_)
  ipra_enter [_hd] with [hp,hx,hy,hk,pure] using [subst_pairT,subst_linkData,Fermat.subst_prime,
    subst_integralVariables,subst_pureColumns]
  exact clears_congr (RationalFiniteFubini.column_sum_at _ _ _ _)
    (covers_column _ _ _ _ _ _ _ _ hp hx hy (Common.le_of_lt_succ hk) pure)

#print axioms covers_column
#print axioms gamma_clears

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
