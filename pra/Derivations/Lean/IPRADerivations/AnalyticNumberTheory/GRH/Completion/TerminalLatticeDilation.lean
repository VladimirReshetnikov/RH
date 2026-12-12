import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSlope

/-! Build a simultaneous lattice with signed multipliers on all
three field actions. The last two actions use the same local index
allowance, applied directly to each inverse determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (ratio nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalIndexSplit (scaleMatrix inside commute_scale)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (lift same mul trans symm compose refl assoc)
open TerminalInverseCheck (witness)
open TerminalInverseColumn (regular)
open TerminalLatticeMap (carries change_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open private move exchange from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeField

private theorem exchange_scaled (F A U c d m : PTm n) :
    Γ ⊢[PRAAx] same (mul (gain F A c m) (gain F U d m) m)
      (mul (gain F U d m) (gain F A c m) m) m := by
  have a := commute_scale (Γ := Γ) (gain F A c m) d (action F U m) m
  have b := compose (refl (scaleMatrix d m) m) (exchange (Γ := Γ) F A U c m)
  have e := assoc (Γ := Γ) (scaleMatrix d m) (action F U m) (gain F A c m) m
  exact trans (trans a b) (symm e)

def chargedBasis (p F A U V c d m : PTm n) :=
  joint p (scaled F A c m) (scaled F U d m) (scaled F V d m) m

ipra_subst chargedBasis [subst_joint,subst_scaled]

def chargedMaps (p F A U V c d m J K L : PTm n) :=
  let X := scaled F A c m
  let Y := scaled F U d m
  let Z := scaled F V d m
  let B := chargedBasis p F A U V c d m
  nonzero (determinant B m) ⋏
    carries p (gain F A c m) B B (firstMap p X Y Z m J) m ⋏
    carries p (gain F U d m) B B (secondMap p X Y Z m K) m ⋏
    carries p (gain F V d m) B B (thirdMap p X Y Z m L) m

theorem charged_maps (p F A U V c d m J K L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hu : Γ ⊢[PRAAx] rowShape U m zero) (hv : Γ ⊢[PRAAx] rowShape V m zero)
    (h : Γ ⊢[PRAAx] unitRelations p (scaled F A c m) (scaled F U d m) (scaled F V d m) m J K L) :
    Γ ⊢[PRAAx] chargedMaps p F A U V c d m J K L := by
  have x := scaled_read F A c m hm hf ha
  have y := scaled_read F U d m hm hf hu
  have z := scaled_read F V d m hm hf hv
  have xy := move _ _ _ _ _ x y (exchange_scaled F A U c d m)
  have xz := move _ _ _ _ _ x z (exchange_scaled F A V c d m)
  have yz := move _ _ _ _ _ y z (exchange_scaled F U V d d m)
  have all := simultaneous p (scaled F A c m) (scaled F U d m) (scaled F V d m) m J K L
    hp xy xz yz (on_units _ _ _ _ _ _ _ _ h)
  have a := change_action (symm x) all.andE₂.andE₁
  have b := change_action (symm y) all.andE₂.andE₂.andE₁
  have e := change_action (symm z) all.andE₂.andE₂.andE₂
  exact .andI all.andE₁ (.andI a (.andI b e))

#print axioms charged_maps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
