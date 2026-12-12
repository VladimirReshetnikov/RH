import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPrimePowerCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainSmoothing
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound

/-! The weighted valuation row and the smoothed Mangoldt row use
the same literal harmonic prime logarithm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainMangoldtRow

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt wt_at)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerMangoldt (lam_pw)
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderHarmonicBound (logNum twistedResidue)
open TerminalLocalPrimeGain (row positivePart)
open TerminalGainSmoothing (kernel)
open PrimeRemainderPlaceWeights (placeWeight placeCutoff offWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the exact weighted local row in terms of the original
positive smoothing factor and the finite Mangoldt weight. -/
theorem weighted_at (d p e Y W N M F : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) :
    let q := pw p e
    let χ := monus one (inst2 quadP q d)+inst2 quadM q d
    Γ ⊢[PRAAx] (isP p*logNum M F p)*row d p e Y W (fact N) ≐
      χ*Lam wt q (pairT M F)*positivePart p e Y W (fact N) := by
  intro q χ
  have char := TerminalGainPrimePowerCharacter.coefficient d p e hd odd hp he
  have log : Γ ⊢[PRAAx] Lam wt q (pairT M F) ≐ isP p*logNum M F p :=
    (lam_pw wt hp he (pairT M F)).eqTrans (congrMul (.eqRefl _) (wt_at p M F))
  dsimp only [row,χ,q]
  ipra_rw [char,log]
  ipra_ring

/-- The class-one order gives exactly the masked harmonic
smoothing row, with the partner weight on its original cutoff. -/
theorem class_one (d p e q Q x N b member M F : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (he : Γ ⊢[PRAAx] e ≐ succ (pred e))
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let W := placeWeight member x N b
    let C := placeCutoff member x N
    let j := pw p e
    Γ ⊢[PRAAx] eqb (rem j q) (rem one q)*(isP p*logNum M F p)*row d p e (x*b) W (fact N) ≐
      W*(twistedResidue d q j*Lam wt j (pairT M F)*kernel j C one (fact N)) := by
  intro W C j
  let r := eqb (rem j q) (rem one q)
  have smoothing := TerminalGainSmoothing.class_one p e member Q x N b hQ hx hN hb div
  have value := weighted_at d p e (x*b) W N M F hd odd hp he
  refine (mul_assoc r _ _).eqTrans ((congrMul (.eqRefl r) value).eqTrans ?_)
  ipra_rw [smoothing]
  dsimp only [r,twistedResidue]
  ipra_ring

/-- The only nonzero full-place branch uses the low partner weight
and the original far-to-near cutoff ratio. -/
theorem full_live (d p e Q x N b M F : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (he : Γ ⊢[PRAAx] e ≐ succ (pred e))
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    let W := offWeight x N b
    let j := pw p e
    let χ := monus one (inst2 quadP j d)+inst2 quadM j d
    Γ ⊢[PRAAx] x*((isP p*logNum M F p)*row d p e b W (fact N)) ≐
      W*(χ*Lam wt j (pairT M F)*kernel j N x (fact N)) := by
  intro W j χ
  let v := χ*Lam wt j (pairT M F)
  let P := positivePart p e b W (fact N)
  have middle : Γ ⊢[PRAAx] x*(v*P) ≐ v*(x*P) := by ipra_ring
  have read := (congrMul (.eqRefl x) (weighted_at d p e b W N M F hd odd hp he)).eqTrans middle
  exact read.eqTrans ((congrMul (.eqRefl v) (TerminalGainSmoothing.full_live p e Q x N b hQ hx hN hb div)).eqTrans
    (by dsimp only [v,W,j]; ipra_ring))

#print axioms weighted_at
#print axioms class_one
#print axioms full_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainMangoldtRow
