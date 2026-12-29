import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBalancedMass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartPush

/-! # Balances on the selected cells of one chart

For a central input table, the selected mass agrees exactly with
the standard mass at the least conjugate. The balance equations
are only required at codes that pass the chart test. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B W : PTm 2}
  {p a m h i r L x w j X : PTm n}

def chartBalances (F G B W : PTm 2) (p a m h L x i r w : PTm n) :=
  let P := Syn.shift p
  let A := Syn.shift a
  let M := Syn.shift m
  let z := fstT (Syn.shift r)
  let Y := pieceResidue P A M z (var 0)
  Fm.all (lt (var 0) (size (pieceModulus P A) M M) ⟶
    chartHit F G B P A M (Syn.shift L) (Syn.shift x) Y (Syn.shift i) (Syn.shift r) (var 0) ⟶
    balancedKeys W P A M (Syn.shift h) z (var 0) (Syn.shift w))

ipra_subst chartBalances [Syn.shift_subst,Syn.subst_shift,subst_size,subst_pieceModulus,subst_chartHit,
  subst_pieceResidue,subst_fstT,subst_balancedKeys]

theorem chartBalances.atIndex (b : Γ ⊢[PRAAx] chartBalances F G B W p a m h L x i r w)
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m))
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i r j) :
    Γ ⊢[PRAAx] balancedKeys W p a m h (fstT r) j w := by
  ipra_obtain ⟨mark,unit,key,piece,_⟩ := hit
  have own : Γ ⊢[PRAAx] chartHit F G B p a m L x (pieceResidue p a m (fstT r) j) i r j :=
    ipra_and [mark,unit,key,piece,.eqRefl _]
  ipra_elim b at j with [hj,own] using [chartBalances,subst_size,subst_pieceModulus,subst_chartHit,
    subst_pieceResidue,subst_fstT,subst_balancedKeys]

theorem chartBalances.mass (H : PTm 2) (u R t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (central : Γ ⊢[PRAAx] centralUnits W (pw p (signatureDepth a m h)) m w)
    (b : Γ ⊢[PRAAx] chartBalances F G B W p a m h L x i r w)
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m))
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i r j) :
    let N := keyCount p a m h
    let y := listedLiftArgs p a m h
    let v := listedArgs L (readingContext p a m h u R t) w
    Γ ⊢[PRAAx] cellMass deepLifts (listedWeights H W) p a m (fstT r) N y v j ≐
      standardMass deepLifts (listedWeights H W) p a m N y v (orbitMinimum (pieceModulus p a) m j) := by
  have piece := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit.andE₂.andE₂.andE₂.andE₁
  have eq := balancedKeys.mass H L u R t hp (splitIntegrals.atIndex tab hi) piece
    (chartBalances.atIndex b hj hit)
  exact eq.eqTrans (standardMass.listedOrbit H L u R t hp central hj hit.andE₂.andE₁).eqSymm

#print axioms chartBalances.atIndex
#print axioms chartBalances.mass

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
