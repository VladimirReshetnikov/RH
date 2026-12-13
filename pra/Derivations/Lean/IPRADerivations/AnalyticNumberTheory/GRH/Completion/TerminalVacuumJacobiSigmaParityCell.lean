import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTarget

/-! At each retained centered cell the masked numerical value equals the actual product at its parity address. Every other cell is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 115000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCell

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open RationalIntegerNormalization (positivePart negativePart positivePart_congr negativePart_congr
  parts_value subst_positivePart subst_negativePart)
open TerminalVacuumJacobiIndex (mode stepIndex subst_mode)
open TerminalVacuumJacobiSigmaParityInverse (bit first second comesFrom readback cover)
open TerminalVacuumJacobiSigmaParityRadius (inBox width support)
open TerminalVacuumJacobiSigmaParityRank (count bound encode)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityDecode (decode side number)
local notation "indexOf" => TerminalVacuumJacobiSigmaParityRank.rank
open TerminalVacuumJacobiSigmaParityBoundary (clippedCell)
open TerminalVacuumJacobiSigmaParityMask (excess keep remove_term fits_of_zero)
open TerminalVacuumJacobiSigmaParityTarget (hit rowIndex colIndex)
open TerminalVacuumJacobiSummand (sample)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open private mode_congr from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiIndex

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (odd : Bool) (p q N c e L t u : PTm n) (a b r s : ZT n) :=
  qmul (sample p q N c e a b (rowIndex L t u)) (sample p q N c e r s (colIndex odd L t u))

theorem read (odd left right : Bool) (p q N c e L t u j k : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] lt t (count L))
    (hu : Γ ⊢[PRAAx] lt u (count L)) (h : Γ ⊢[PRAAx] hit odd left right N L t u j k b s) :
    Γ ⊢[PRAAx] clippedCell left right p q N c e L j k a b r s ≐ value odd p q N c e L t u a b r s :=
  (keep _ _ _ _ (TerminalVacuumJacobiSigmaParitySource.retained odd L t u _ _ ht hu h)).eqTrans
    (qmul_congr (mode_congr p q N c e a b _ _ hN h.andE₁) (mode_congr p q N c e r s _ _ hN h.andE₂))

theorem classify (left right : Bool) (p q N c e L j k : PTm n) (a b r s : ZT n) :
    let x := mode left N b j
    let y := mode right N s k
    let t := indexOf L (first x y)
    let u := indexOf L (second x y)
    Γ ⊢[PRAAx] (clippedCell left right p q N c e L j k a b r s ≐ qzero) ⋎
      (lt t (count L) ⋏ lt u (count L) ⋏
        (hit false left right N L t u j k b s ⋎ hit true left right N L t u j k b s)) := by
  intro x y t u
  exact .orE (zero_or_succ (excess L x y))
    (.orI₂ (TerminalVacuumJacobiSigmaParitySource.position L x y (fits_of_zero L x y Prf.hyp0)))
    (.orI₁ (remove_term L x y _ Prf.hyp0))

#print axioms read
#print axioms classify

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityCell
