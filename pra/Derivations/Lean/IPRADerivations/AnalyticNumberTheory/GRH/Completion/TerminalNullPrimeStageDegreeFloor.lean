import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveDigits

/-! # A lower bound for the degree of either prime stage

The reduced label one contributes the entire long order to the box total.
For the full rank, exact counts identify this total with the trace degree,
independently of the marks and of the length of the edge table. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LiftSubst.Theta (curveLast curve_digits)
open ReducedResidues (unitRank unit_rank labels)
open SiteRead (tableBounds exactCounts full_stage_degree)
open TerminalNullChoice.Stage (baseShift boxOffset)
open TerminalOriginalPrimeGainSum (classOneMask)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stage_degree_long (D q places x N b m h j g : PTm n) (hD : Γ ⊢[PRAAx] le two D) :
    Γ ⊢[PRAAx] le (x*b) (stageDegree D q places x N b m h j g) := by
  let i := unitRank D one
  let A := residueOrders D q x b
  let W := residueWeights D places x N b
  let J := boxOffset m h j g
  have place := unit_rank D one (le_trans Common.one_le_two hD) hD (coprime_one D)
  have hi : Γ ⊢[PRAAx] lt i (phi D) := place.andE₁
  have mask : Γ ⊢[PRAAx] classOneMask q (entry (labels D) i) ≐ one :=
    eqb_of_eq (congrAp2 remF place.andE₂ (.eqRefl q))
  have reads := actual_weights (Γ := Γ) D q places x N b
  ipra_specialize reads at i as row with [hi] using [weightRows,subst_weightAt]
  have long : Γ ⊢[PRAAx] entry A i ≐ x*b :=
    row.andE₁.eqTrans ((congrMul mask (.eqRefl _)).eqTrans (one_mul _))
  have total := sum_term_le boxRow (x := pairT (pairT A W) (pairT m J)) hi
  exact le_trans (le_congr long (.eqRefl _) (le_add_right _ _))
    (le_congr (box_row_at A W m J i) (.eqRefl _) total)

theorem stage_degree_far (D q places x N b m h j g : PTm n)
    (hD : Γ ⊢[PRAAx] le two D) (hx : Γ ⊢[PRAAx] le one x)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b) :
    Γ ⊢[PRAAx] le N (stageDegree D q places x N b m h j g) := by
  have first := le_congr (one_mul N) (.eqRefl _)
    (mul_le_mul_right N (le_trans Common.one_le_two hD))
  have base := le_trans first (dvd_le_of_pos div (Common.pos_of_one_le hb))
  have long := le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hx)
  exact le_trans base (le_trans long (stage_degree_long D q places x N b m h j g hD))

theorem curve_last_far {N p d : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le N d) :
    Γ ⊢[PRAAx] le N (pw p (succ (curveLast p d))) :=
  le_trans hd (le_of_lt (curve_digits p d hp (le_trans hN hd)).andE₂.andE₂)

namespace PrimeStage

variable (a : PrimeStage n)

theorem trace_degree_eq (r V G Z : PTm n)
    (hm : Γ ⊢[PRAAx] lt one a.m) (hh : Γ ⊢[PRAAx] le one a.h)
    (room : Γ ⊢[PRAAx] le (baseShift a.m a.h) (succ two*a.g))
    (columns : Γ ⊢[PRAAx] tableBounds V r (phi a.D) a.rank)
    (hist : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank) :
    Γ ⊢[PRAAx] a.traceDegree r V a.rank G Z ≐ a.degree :=
  full_stage_degree (residueOrders a.D a.q a.x a.b) (residueWeights a.D a.places a.x a.N a.b)
    a.m a.h a.j a.g V G Z r (phi a.D) a.rank hm hh room (le_refl _) columns hist

theorem trace_degree_far (r V G Z : PTm n) (ok : Γ ⊢[PRAAx] a.valid)
    (hD : Γ ⊢[PRAAx] le two a.D)
    (columns : Γ ⊢[PRAAx] tableBounds V r (phi a.D) a.rank)
    (hist : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank) :
    Γ ⊢[PRAAx] le a.N (a.traceDegree r V a.rank G Z) := by
  unfold valid at ok
  ipra_rcases ok as ⟨_,_,_,hx,_,hb,div,hm,hh,room,_⟩
  exact le_congr (.eqRefl _) (a.trace_degree_eq r V G Z hm hh room columns hist).eqSymm
    (stage_degree_far a.D a.q a.places a.x a.N a.b a.m a.h a.j a.g hD hx hb div)

theorem trace_last_far (r V G Z : PTm n) (ok : Γ ⊢[PRAAx] a.valid)
    (hD : Γ ⊢[PRAAx] le two a.D)
    (columns : Γ ⊢[PRAAx] tableBounds V r (phi a.D) a.rank)
    (hist : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank) :
    Γ ⊢[PRAAx] le a.N (pw a.p (succ (curveLast a.p (a.traceDegree r V a.rank G Z)))) := by
  have lower := a.trace_degree_far r V G Z ok hD columns hist
  unfold valid at ok
  ipra_rcases ok as ⟨hp,_,_,hx,near,_⟩
  exact curve_last_far hp (le_trans hx near) lower

#print axioms trace_degree_eq
#print axioms trace_degree_far
#print axioms trace_last_far

end PrimeStage

#print axioms stage_degree_long
#print axioms stage_degree_far
#print axioms curve_last_far

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
