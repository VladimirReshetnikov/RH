import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassCount
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainSelectedCount
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceFold

/-! The original class-one gain at each dense index is its far
baseline minus the near-to-far correction on selected partners. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassBalance

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalGainPlaceArithmetic (denseTerm)
open TerminalGainPlaceFold (subst_denseTerm)
open TerminalGainPlaceCorrection (farValue correction row_balance)
open TerminalOriginalPrimeGain (selected partnerAt)
open TerminalOriginalPrimeGainSum (unitMask classOneMask)
open TerminalGainPlaceMembership (distinct)
open TerminalGainSelectedCount (members)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (d q Q j places x N b : PTm n) :=
  pairT (TerminalGainPartnerCount.data q Q j places) (pairT (pairT d x) (pairT N b))

ipra_subst data [TerminalGainPartnerCount.subst_data]

def term (d q Q j places x N b τ : PTm n) :=
  (unitMask Q τ*classOneMask q τ)*denseTerm d Q places x N b (x*b) τ j

private theorem subst_unitMask {m : ℕ} (σ : Fin n → PTm m) (Q τ : PTm n) :
    Syn.subst σ (unitMask Q τ) = unitMask (Syn.subst σ Q) (Syn.subst σ τ) := by
  simp only [unitMask,TerminalGainPartnerCount.subst_gcd,subst_eqb,PTm.subst_succ,PTm.subst_zero,one]

ipra_subst term [subst_unitMask,TerminalOriginalPrimeGainSum.subst_classOneMask,subst_denseTerm]

private def readTerm (τ z : PTm n) :=
  let v := fstT z
  let u := sndT z
  let moduli := fstT v
  let prime := sndT v
  let a := fstT u
  let b := sndT u
  term (fstT a) (fstT moduli) (sndT moduli) (fstT prime) (sndT prime) (sndT a) (fstT b) (sndT b) τ

ipra_subst readTerm [subst_term]

def body : PTm 2 := readTerm (var 0) (var 1)

theorem body_at (d q Q j places x N b τ : PTm n) :
    Γ ⊢[PRAAx] inst2 body τ (data d q Q j places x N b) ≐ term d q Q j places x N b τ := by
  ipra_eval [body,subst_readTerm]
  dsimp only [readTerm,data,TerminalGainPartnerCount.data]
  ipra_pair_simp

open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderPlaceWeights (offWeight subst_offWeight)
open TerminalGainPlaceCorrection (clipped nearValue)

ipra_subst clipped [subst_inst2,quo,subst_ap2]
ipra_subst farValue [subst_clipped,subst_offWeight,fact]
ipra_subst nearValue [subst_clipped,fact]
ipra_subst correction [subst_farValue,subst_nearValue]

private theorem prefix_balance (d q Q j places x N b L : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b) (divB : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let C := correction d j x N b
    let F := farValue d j x N b
    Γ ⊢[PRAAx] ap2 (sumF body) L (data d q Q j places x N b)+
      C*ap2 (sumF TerminalGainSelectedCount.body) L (TerminalGainPartnerCount.data q Q j places) ≐
      F*ap2 (sumF TerminalGainClassCount.body) L (pairT q Q) := by
  intro C F
  ipra_sum_lin on L [_inside] with [hQ,hx,hN,hb,divB]
    using [C,F,subst_data,TerminalGainPartnerCount.subst_data,subst_correction,subst_farValue]
  let Δ := lt (var 0) (Syn.shift L)::Γ.map Fm.shift
  let sh (t : PTm n) := Syn.shift t
  let τ : PTm (n+1) := var 0
  have place := body_at (Γ := Δ) (sh d) (sh q) (sh Q) (sh j) (sh places) (sh x) (sh N) (sh b) τ
  have full := TerminalGainClassCount.body_at (Γ := Δ) (sh q) (sh Q) τ
  have selectedAt := TerminalGainSelectedCount.body_read (Γ := Δ) (sh q) (sh Q) (sh j) (sh places) τ
  have row := row_balance (sh d) (sh j) (sh Q) (sh places) (sh x) (sh N) (sh b) τ
    hQ hx hN hb divB
  ipra_rw [place,full,selectedAt]
  let factor := unitMask (sh Q) τ*classOneMask (sh q) τ
  refine Prf.eqTrans ?_ ((congrMul (.eqRefl factor) row).eqTrans ?_)
  all_goals
    dsimp only [factor,term,TerminalGainSelectedCount.marked,TerminalGainSelectedCount.mask,sh,Syn.shift]
    ipra_ring

theorem balance (d q Q j places x N b : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd q Q)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N) (hb : Γ ⊢[PRAAx] le one b)
    (divB : Γ ⊢[PRAAx] dvd (Q*N) b)
    (unitLift : Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j Q ≐ one)
    (injective : Γ ⊢[PRAAx] distinct places) (selectedRows : Γ ⊢[PRAAx] members q Q places) :
    let C := correction d j x N b
    let F := farValue d j x N b
    Γ ⊢[PRAAx] ap2 (sumF body) Q (data d q Q j places x N b)+C*(length places*classOneMask q j) ≐
      F*ap2 (sumF TerminalGainClassCount.body) Q (pairT q Q) := by
  intro C F
  have count := TerminalGainSelectedCount.exact_count q Q j places hq hQ div unitLift injective selectedRows
  exact (congrAdd (.eqRefl _) (congrMul (.eqRefl C) count.eqSymm)).eqTrans
    (prefix_balance d q Q j places x N b Q (le_trans Common.one_le_two hQ) hx hN hb divB)

#print axioms balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassBalance
