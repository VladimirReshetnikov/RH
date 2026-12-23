import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteChargeSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportChoice

/-! # Aligned row selections from a table constant along −p

The actual length k may depend on the site. Its common upper bound
is the only bound needed by the sum of the charges. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchangeFamily)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps)
open ReducedResidues (forwardTable dyadicMarks square_of_negative)
open ClassOneMarks (coversMarks)
open ReducedResidues (invariantUnder subst_invariantUnder oppositeCodes subst_oppositeCodes)
open ModularArithmetic (negativePower subst_negativePower)
open EvenPowerSupport (supportTable subst_supportTable oriented subst_oriented
  supported_disjoint supported_code_choice opposite_code_choice)
open GradeBudget (rowCode rowAgreement subst_rowAgreement carries)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem carries_of_choice {m v J k : PTm n}
    (choice : Γ ⊢[PRAAx] m ≐ zero ⋎ m ≐ v) (read : Γ ⊢[PRAAx] v ≐ rowCode J k) :
    Γ ⊢[PRAAx] carries m J k :=
  .orE choice (.orI₁ .hyp0) (.orI₂ (Prf.hyp0.eqTrans read.wk))

theorem supported_agreement {p D V s J k l : PTm n} (q e : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two l) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two l) D)
    (fixed : Γ ⊢[PRAAx] invariantUnder D (negativePower p D one) V)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (read : Γ ⊢[PRAAx] entry V s ≐ rowCode J k) :
    let M := supportTable p q e D (oriented p D V)
    Γ ⊢[PRAAx] rowAgreement (entry M s) (entry (oppositeCodes p D M) s) J k := by
  intro M
  refine .andI (carries_of_choice (supported_code_choice p q e D V s hs) read)
    (.andI (carries_of_choice (opposite_code_choice q e hD cop fixed hs) read) ?_)
  ipra_rcases supported_disjoint p q e D V s l hD cop small large hs as left | right
  · exact mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq left)
  · exact mul_eq_zero_of_right (Common.eqb_compl_zero_of_eq right)

theorem supported_aligned {p D V J k l r : PTm n} (q e : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two l) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two l) D)
    (fixed : Γ ⊢[PRAAx] invariantUnder D (negativePower p D one) V)
    (data : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi D)) ⟶
      (entry (Syn.shift V) (var 0) ≐ rowCode (entry (Syn.shift J) (var 0)) (entry (Syn.shift k) (var 0)) ⋏
        le (entry (Syn.shift k) (var 0)) (Syn.shift r)))) :
    let M := supportTable p q e D (oriented p D V)
    Γ ⊢[PRAAx] aligned M (oppositeCodes p D M) J k (phi D) r := by
  dsimp only
  unfold aligned
  ipra_enter [hs] with [hD,small,large,fixed] using [subst_entry,subst_rowAgreement,
    subst_negativePower,subst_invariantUnder,subst_oppositeCodes,subst_supportTable,subst_oriented,
    phi,neg,dvd,pw,rem,subst_ap2]
  ipra_scope s sh Δ shifting [q,e]
  have range : Δ ⊢[PRAAx] lt s (Syn.shift (phi D)) := by
    simpa only [Syn.shift,phi,subst_ap2] using hs
  have v := data.allOpen.wk.impE range
  exact .andI (supported_agreement q' e' hD (ReducedResidues.shift_coprime cop).wk small large fixed hs v.andE₁) v.andE₂

/-- The same mark table meets the requirements for the collision bound,
the grade on every edge and the sum over the actual filling. -/
theorem supported_routes {p q D e V J k l r : PTm n} (d : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (div : Γ ⊢[PRAAx] dvd q D)
    (he : Γ ⊢[PRAAx] le one e) (hit : Γ ⊢[PRAAx] dvd q (pw p e+one))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two l) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two l) D)
    (fixed : Γ ⊢[PRAAx] invariantUnder D (negativePower p D one) V)
    (data : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi D)) ⟶
      (entry (Syn.shift V) (var 0) ≐ rowCode (entry (Syn.shift J) (var 0)) (entry (Syn.shift k) (var 0)) ⋏
        le (entry (Syn.shift k) (var 0)) (Syn.shift r)))) :
    let M := supportTable p q e D (oriented p D V)
    let U := oppositeCodes p D M
    Γ ⊢[PRAAx] coversMarks q D M (dyadicMarks p D) ⋏
      exchangeFamily (forwardTable p D (positiveGaps two d) d) M U (phi D) d ⋏
      aligned M U J k (phi D) r := by
  intro M U
  refine .andI (EvenPowerSupport.supported_covers_dyadic _ _ _ _ _ he ?_) (.andI
    (EvenPowerSupport.supported_exchange d hD cop hq div he hit (OddPowerPeriod.divides _ _ _ small large)
      (square_of_negative hD cop fixed))
    (supported_aligned q e hD cop small large fixed data))
  ipra_enter [hs] using [subst_entry,phi,subst_ap2]
  ipra_scope s sh Δ
  have range : Δ ⊢[PRAAx] lt s (Syn.shift (phi D)) := by
    simpa only [Syn.shift,phi,subst_ap2] using hs
  have code := (data.allOpen.wk.impE range).andE₁
  exact OrderTactics.ne_zero_of_one_le (le_congr (.eqRefl _) code.eqSymm (Common.one_le_succ _))

#print axioms supported_routes
#print axioms supported_agreement
#print axioms supported_aligned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
