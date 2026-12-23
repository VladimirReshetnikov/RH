import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageShortHit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOrderCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleConductor

/-! # Choosing the inert rate at the source

The two special residues pay the full lift count. Outside them the
multiplier is one. A short odd hit gives both the support exponent
and the dyadic hypotheses for zero rate once the marks cover the
required labels. The hit index is independent of the stage depth. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open PrimeRemainderAdmissibleRanks (nearRank fieldExponent placePeriod)
open private leastExponent from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

namespace PrimeRemainderAdmissibleConductor

theorem nearRank_dvd_conductor {n : ℕ} {Γ : List (Fm PTm n)} (q x : PTm n) :
    Γ ⊢[PRAAx] dvd (nearRank x) (conductor q x) := by
  let k := leastExponent (num 4) x
  have leK : Γ ⊢[PRAAx] le k (fieldExponent x) := by
    change Γ ⊢[PRAAx] le k (num 22*k)
    exact le_of_eq_add (d := num 21*k) (by ipra_ring)
  refine dvd_trans_all (Common.pw_dvd_of_le two leK)
    (dvd_of_multiple (k := q*(num 3*placePeriod (fieldExponent x))) ?_)
  unfold conductor
  ipra_ring

#print axioms nearRank_dvd_conductor

end PrimeRemainderAdmissibleConductor

namespace TerminalNullFrame.PrimeStage

open ReducedResidues (dyadicMarks)
open TerminalOriginalPrimeLoss (liftMultiplier)
open TerminalDeterminantProduct (ordinaryResidue ordinary_lifts special_lifts)
open private cases_of_residue from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalReduction

variable {Γ : List (Fm PTm 1)}

private theorem ordinary_miss {L p : PTm 1} (h : Γ ⊢[PRAAx] ordinaryResidue L p) :
    Γ ⊢[PRAAx] neg (dvd L (p+one)) :=
  .impI (h.andE₂.wk.impE (dvd_congr (succ_eq_add_one p).eqSymm .hyp0))

/-- Decide the rate once, before selecting a lift, row or word. The
order and the short-hit index are fixed for the entire product. -/
theorem inert_rates (p q L : PTm 1) (hq : Γ ⊢[PRAAx] le one q)
    (cop : Γ ⊢[PRAAx] gcd p q ≐ one) :
    let o := OppositeOrder.order p q
    let i := half o
    Γ ⊢[PRAAx] (liftMultiplier L p ≐ L) ⋎
      ((liftMultiplier L p ≐ one) ⋏
        (OppositeOrder.test p q L ⋎
          (neg (dvd L (p+one)) ⋏ (o ≐ succ (two*i)) ⋏
           lt (pw p (two*i)) L ⋏ dvd q (pw p (succ (two*i))+one)))) := by
  intro o i
  ipra_cases (cases_of_residue L p) as [ordinary,special] with [hq,cop]
  · refine .orI₂ (.andI (ordinary_lifts _ _ ordinary) ?_)
    ipra_cases (OppositeOrder.test_or_short_hit p q L hq cop) as [gate,hit] with [ordinary]
    · exact .orI₁ gate
    exact .orI₂ (.andI (ordinary_miss ordinary) hit)
  exact .orI₁ (special_lifts _ _ special)

theorem inert_coverage_cases (a : PrimeStage 1) (k : PTm 1)
    (ok : Γ ⊢[PRAAx] a.valid) (inert : a.branch = .inert)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (large : Γ ⊢[PRAAx] dvd (pw two k) a.D) :
    let L := pw two k
    let o := OppositeOrder.order a.p a.q
    let i := half o
    Γ ⊢[PRAAx] ((liftMultiplier L a.p ≐ L) ⋏ a.earlyCovered L L) ⋎
      ((liftMultiplier L a.p ≐ one) ⋏
        (a.earlyCovered L one ⋎
          (neg (dvd L (a.p+one)) ⋏
            ((o ≐ succ (two*i)) ⋏ lt (pw a.p (two*i)) L ⋏ dvd a.q (pw a.p (succ (two*i))+one)) ⋏
            (coversMarks a.q a.D a.marks (dyadicMarks a.p a.D) ⟶ a.earlyCovered L zero)))) := by
  intro L o i
  have cop := Gcd.coprime_divisors (gcd_prime ok.andE₁ ok.andE₂.andE₁) (dvd_refl a.p) hd
  ipra_cases (inert_rates a.p a.q L hq cop) as [full,other] with [ok,hq,hd,large]
  · exact .orI₁ (.andI full (a.covered_of_le ok (le_refl L)))
  refine .orI₂ (.andI other.andE₁ ?_)
  ipra_cases other.andE₂ as [gate,rare] with [ok,hq,hd,large]
  · exact .orI₁ (a.covered_of_order L ok hq hd inert gate)
  refine .orI₂ (.andI rare.andE₁ (.andI rare.andE₂ ?_))
  ipra_enter [marks] with [ok,rare,large]
  exact a.covered_of_dyadic k L zero ok inert rare.andE₁ large marks

/-- A short hit uses the chosen orbit table. Both other cases keep
the original marks, which may be the empty table. -/
theorem inert_row_cases (a : PrimeStage 1) (k W : PTm 1)
    (ok : Γ ⊢[PRAAx] a.valid) (inert : a.branch = .inert)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (large : Γ ⊢[PRAAx] dvd (pw two k) a.D) :
    let L := pw two k
    let o := OppositeOrder.order a.p a.q
    let i := half o
    Γ ⊢[PRAAx] ((liftMultiplier L a.p ≐ L) ⋏ a.earlyCovered L L) ⋎
      ((liftMultiplier L a.p ≐ one) ⋏
        (a.earlyCovered L one ⋎
          (neg (dvd L (a.p+one)) ⋏
            ((o ≐ succ (two*i)) ⋏ lt (pw a.p (two*i)) L ⋏ dvd a.q (pw a.p (succ (two*i))+one)) ⋏
            a.shortFacts L i W))) := by
  intro L o i
  ipra_cases (a.inert_coverage_cases k ok inert hq hd large) as [full,rest] with [ok,hq,hd,large]
  · exact .orI₁ full
  refine .orI₂ (.andI rest.andE₁ ?_)
  ipra_cases rest.andE₂ as [early,rare] with [ok,hq,hd,large]
  · exact .orI₁ early
  have hit := rare.andE₂.andE₁
  exact .orI₂ (.andI rare.andE₁ (.andI hit
    (a.short_hit k i W ok inert hq hd rare.andE₁ large hit.andE₂.andE₁ hit.andE₂.andE₂)))

#print axioms inert_rates
#print axioms inert_coverage_cases
#print axioms inert_row_cases

end TerminalNullFrame.PrimeStage
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
