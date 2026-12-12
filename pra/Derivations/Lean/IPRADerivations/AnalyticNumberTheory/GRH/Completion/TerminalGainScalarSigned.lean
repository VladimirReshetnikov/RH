import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarCredit

/-! Put the original scalar imbalance on the literal source-gain
scale used by the signed short-column price. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarSigned

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open TerminalGainCofinalSource (data)
open TerminalGainScalarAmounts (amount)
open TerminalGainScalarCredit (correction)
open TerminalGainScalarMesh (errorBound)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne allUnits)

variable {Γ : List (Fm PTm 1)}

def denominator (s : Inputs) (x t B P V : PTm 1) :=
  let z := data s x t B P
  V*fact (harmonicHorizon (atNear s x t))*(phi z.modulus*(z.far*fact x))

def gain (s : Inputs) (x t B P M L V : PTm 1) : ZT 1 :=
  let z := data s x t B P
  let config := atNear s x t
  let u := length z.places
  let c := totalPlaceCount x
  let F := fact (harmonicHorizon config)
  let G := fact L
  let J := denominator s x t B P V
  let D := z.rank*allUnits z (column M L) z.far (var 0)
  ZT.ofNat (z.base*(V*G*amount true config u c x+V*F*correction true s x t B P M L)+J*D)-
    ZT.ofNat (z.base*(V*G*amount false config u c x+V*F*correction false s x t B P M L+
      errorBound config u c x L))

private theorem signed_of_le {n : ℕ} {Δ : List (Fm PTm n)} (a b J g : PTm n)
    (h : Δ ⊢[PRAAx] le a (b+J*g)) :
    Δ ⊢[PRAAx] zle (ZT.ofNat a-ZT.ofNat b) (ZT.ofNat J*ZT.ofNat g) := by
  apply zle_of_comb (sl h) ?_ (nn_sl h)
  simp only [sl_def,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_add,Q.mk_mul,map_add,map_mul]
  ring

/-- The original signed scalar gain lower-bounds the unchanged
unrounded weighted table value on the same harmonic mesh. -/
theorem lower (s : Inputs) (x t B P M L V : PTm 1)
    (right : s.rightModulus = one)
    (guards : Γ ⊢[PRAAx] TerminalGainCofinalSource.ready (data s x t B P) (totalPlaceCount x))
    (clocks : let z := data s x t B P
      Γ ⊢[PRAAx] TerminalGainScalarMesh.ready (atNear s x t) (length z.places) (totalPlaceCount x) M L V) :
    let z := data s x t B P
    let w := column M L
    let value := classOne z w z.far (var 0)+z.rank*allUnits z w z.far (var 0)
    Γ ⊢[PRAAx] zle (gain s x t B P M L V)
      (ZT.ofNat (denominator s x t B P V)*ZT.ofNat value) := by
  intro z w value
  exact signed_of_le _ _ _ _ (TerminalGainScalarCredit.credit s x t B P M L V right guards clocks)

#print axioms lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainScalarSigned
