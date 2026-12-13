import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalPlaces

/-! Combine scalar valuations before rounding the principal gain.
The local scale retains the full factorial and squared denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Products (fact)
open RationalMonicSplitPlaceComparison (diagonal subst_diagonal nonzeroEntries subst_nonzeroEntries)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def principalRowAt (z : SourceData) (u R : ZB) (A h r : PTm 1) (p q m y : PTm n) :=
  let Z := scalarAt z.baseLogDen y
  let H := Z*Z
  let F := fact (scalarAt z.far y)
  let X := inst2 (principal z) p y
  let L := inst2 z.signed.neg p y
  let a := scalarAt A y
  factorValues u p q m (H*(F*a)) (pairT p y) ⋏
    zle (ZT.ofNat (scalarAt h y)*(ZT.ofNat (a*scalarAt r y)*
        (ZT.ofNat (scalarAt z.lifts y*X*H)-ZT.ofNat L)-ZT.ofNat H*R.val p y))
      (u.sum m (pairT p y))

theorem principal_at_of_rows (z : SourceData) (u R : ZB) (A h r : PTm 1) (p q m y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (rows : Γ ⊢[PRAAx] principalRowAt z u R A h r p q m y) :
    Γ ⊢[PRAAx] principalAt z R A h r p (determinant (diagonal q m) m) y :=
  PolynomialBisection.zle_trans rows.andE₂ (valuation_of_rows _ _ _ _ _ _ hp hs rows.andE₁)

variable {Δ : List (Fm PTm 1)}

def principalRows (z : SourceData) (u R : ZB) (A h r q m N : PTm 1) := Fm.all
  (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    principalRowAt z u R A h r (var 0) (Syn.shift q) (Syn.shift m) (var 1))

theorem principal_places_of_rows (z : SourceData) (u R : ZB) (A h r q m N : PTm 1)
    (hs : Δ ⊢[PRAAx] nonzeroEntries q m)
    (rows : Δ ⊢[PRAAx] principalRows z u R A h r q m N) :
    Δ ⊢[PRAAx] principalPlaces z R A h r (determinant (diagonal q m) m) N := by
  unfold principalPlaces
  ipra_enter [hi,hp] with [hs] using [subst_nonzeroEntries,subst_determinant,subst_diagonal]
  exact principal_at_of_rows z u R A h r _ _ _ _ hp hs ((rows.allOpen.wk.wk.impE hi).impE hp)

theorem finite_of_principal_rows (z : SourceData) (u R : ZB) (A h r q m N : PTm 1)
    (hz : Δ ⊢[PRAAx] le one z.baseLogDen)
    (hs : Δ ⊢[PRAAx] nonzeroEntries q m)
    (rows : Δ ⊢[PRAAx] principalRows z u R A h r q m N) :
    Δ ⊢[PRAAx] TerminalCorrectedGain.tests (copiesAt z r) (correction z A r R)
      (clearing z A) (determinant (diagonal q m) m) (clearing z A) h N N (var 0) :=
  finite_of_principal _ _ _ _ _ _ _ hz (principal_places_of_rows _ _ _ _ _ _ _ _ _ hs rows)

#print axioms principal_places_of_rows
#print axioms finite_of_principal_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
