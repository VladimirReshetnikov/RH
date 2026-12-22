import IPRADerivations.Algebra.FiniteSeries.ActiveGapCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDirectedCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceCollision

/-! # Offset and collision charges at one directed edge

The collision loss retains both marks and the clipped excess of
the source over the routed partner. Only powers below N pay B+H. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Algebra.FiniteSeries (cutoff_quotient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.BackwardViability (lt_two_of_bit)
open LeanProofs.IPRA.Signum (sg sg_succ)
open ReducedResidues (label labels)
open PrimeRemainderPlaceWeights (placeWeight subst_placeWeight placeCutoff)
open TerminalNullChoice (liveMask subst_liveMask live_bit correction subst_correction correction_bound)
open TerminalOriginalPrimeGainSum (classOneMask)
open TerminalLocalPrimeGain (multiplicity)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem multiplicity_le_first (d p e : PTm k) :
    Γ ⊢[PRAAx] le (multiplicity d p e) (multiplicity d p one) := by
  have odd : Γ ⊢[PRAAx] par (one : PTm k) ≐ one :=
    (par_succ zero).eqTrans ((congrMonus (.eqRefl _) par_zero).eqTrans (monus_zero _))
  have bit := Order.le_of_lt_succ (lt_two_of_bit (par_cases (Γ := Γ) e))
  dsimp only [TerminalLocalPrimeGain.multiplicity]
  exact Common.mul_le_mul (le_congr (.eqRefl _) (sg_succ zero).eqSymm (Common.sg_le_one e))
    (Common.add_le_add (le_refl _) (mul_le_mul_left _ (mul_le_mul_left _
      (le_congr (.eqRefl _) odd.eqSymm bit))))

def collisionExcess (u q places x N b τ υ M M' : PTm k) :=
  liveMask q τ M*liveMask q υ M'*monus (x*b) (u*placeWeight (TerminalOriginalPrimeGain.selected places υ) x N b)

ipra_subst collisionExcess [subst_liveMask,TerminalOriginalPrimeGainSum.subst_selected,subst_placeWeight]

theorem correction_cap (u D q places x N b m B H τ υ M M' : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] le (correction u (classOneMask q τ*(x*b)*eqb M zero)
      (classOneMask q υ*(x*b)*eqb M' zero) (placeWeight (TerminalOriginalPrimeGain.selected places τ) x N b)
      (placeWeight (TerminalOriginalPrimeGain.selected places υ) x N b) m B H)
      (u*(B+H) + collisionExcess u q places x N b τ υ M M') := by
  let r := liveMask q υ M'
  let f := TerminalOriginalPrimeGain.selected places υ
  have raw := correction_bound u D q places x N b m B H τ υ M M' hD hx hN hb div hu
  have live := Order.le_of_lt_succ (lt_two_of_bit (live_bit (Γ := Γ) q τ M))
  have long := Common.mul_le_mul (Common.mul_le_mul live (Common.monus_le_self one r))
    (mul_le_mul_right (u*B) (Common.sg_le_one (monus (placeCutoff f x N) u)))
  have src : Γ ⊢[PRAAx] le (TerminalOriginalPrimeGain.selected places τ) one := Common.sg_le_one _
  have short := Common.mul_le_mul (Common.mul_le_mul
    (Common.mul_le_mul src (Common.monus_le_self one f)) (Common.sg_le_one (monus N (x*u))))
    (mul_le_mul_right H (Common.monus_le_self u one))
  ipra_le [r,f,collisionExcess] sl raw + sl long + sl short

def collisionFee (p q places x N b τ υ M M' e : PTm k) :=
  quo (fact N) (pw p e)*collisionExcess (pw p e) q places x N b τ υ M M'
ipra_subst collisionFee [fact,pw,quo,subst_ap2,subst_collisionExcess]

theorem surcharge_bound (d p e q D places x N b M m B H s t : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (ht : Γ ⊢[PRAAx] lt t (phi D)) :
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    let μ := multiplicity d p one
    Γ ⊢[PRAAx] le (credit d p e N (surcharge (pw p e) M A W m B H s t))
      (sg (monus N (pw p e))*(μ*fact N*(B+H)) +
        μ*collisionFee p q places x N b (label D s) (label D t) (entry M s) (entry M t) e) := by
  intro A W μ
  have reads := actual_weights (Γ := Γ) D q places x N b
  have src : Γ ⊢[PRAAx] weightAt A W (labels D) q places x N b s := by
    ipra_elim reads at s with [hs] using [weightRows,subst_weightAt]
  have dst : Γ ⊢[PRAAx] weightAt A W (labels D) q places x N b t := by
    ipra_elim reads at t with [ht] using [weightRows,subst_weightAt]
  unfold credit collisionFee
  refine cutoff_quotient (pw_one_le hp e) (multiplicity_le_first d p e) ?_
    (surcharge_zero _ M m B H hD hx hN hb div reads hs ht)
  unfold surcharge keptAt
  ipra_rw [src.andE₁,dst.andE₁,src.andE₂,dst.andE₂] using [subst_correction]
  exact correction_cap _ D q places x N b m B H (label D s) (label D t)
    (entry M s) (entry M t) hD hx hN hb div (pw_one_le hp e)

#print axioms multiplicity_le_first
#print axioms correction_cap
#print axioms surcharge_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
