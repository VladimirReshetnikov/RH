import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeThree

/-! Specialize to the scaled Gram multiplier and the two ordinary
cofactors. Their commutations follow from the field multiplication
law, with the scale retained on the first action. -/

set_option autoImplicit false
set_option maxHeartbeats 305000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalIndexSplit (scaleMatrix dilate dilate_lift commute commute_scale)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (lift same mul trans symm compose refl assoc)
open TerminalInverseColumn (represented)
open TerminalLatticeMap (carries change_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaled (F A c m : PTm n) := dilate c (multiplicationMatrix F A m) m
def gain (F A c m : PTm n) := mul (scaleMatrix c m) (action F A m) m

theorem scaled_read (F A c m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero) :
    Γ ⊢[PRAAx] same (lift (scaled F A c m) m) (gain F A c m) m := by
  have a : Γ ⊢[PRAAx] same (lift (multiplicationMatrix F A m) m) (action F A m) m :=
    represented _ _ _ hm hf ha
  have b := compose (refl (scaleMatrix c m) m) a
  exact trans (dilate_lift c (multiplicationMatrix F A m) m) b

private theorem move (X Y S T m : PTm n)
    (hx : Γ ⊢[PRAAx] same (lift X m) S m) (hy : Γ ⊢[PRAAx] same (lift Y m) T m)
    (h : Γ ⊢[PRAAx] same (mul S T m) (mul T S m) m) :
    Γ ⊢[PRAAx] commutes Y (lift X m) m := by
    unfold commutes
    have a := compose hx hy
    have b := symm (compose hy hx)
    have c := trans a h
    exact trans c b

private theorem exchange (F A U c m : PTm n) :
    Γ ⊢[PRAAx] same (mul (gain F A c m) (action F U m) m)
      (mul (action F U m) (gain F A c m) m) m := by
  have a := assoc (Γ := Γ) (scaleMatrix c m) (action F A m) (action F U m) m
  have b := compose (refl (scaleMatrix c m) m) (commute (Γ := Γ) F A U m)
  have d := commute_scale (Γ := Γ) (action F U m) c (action F A m) m
  exact trans (trans a b) (symm d)

def fieldBasis (p F A U V c m : PTm n) :=
  joint p (scaled F A c m) (multiplicationMatrix F U m) (multiplicationMatrix F V m) m

def fieldRelations (p F A U V c m J K L : PTm n) :=
  relations p (scaled F A c m) (multiplicationMatrix F U m) (multiplicationMatrix F V m) m J K L

def fieldMaps (p F A U V c m J K L : PTm n) :=
  let X := scaled F A c m
  let Y := multiplicationMatrix F U m
  let Z := multiplicationMatrix F V m
  let B := fieldBasis p F A U V c m
  nonzero (determinant B m) ⋏
    carries p (gain F A c m) B B (firstMap p X Y Z m J) m ⋏
    carries p (action F U m) B B (secondMap p X Y Z m K) m ⋏
    carries p (action F V m) B B (thirdMap p X Y Z m L) m

theorem field (p F A U V c m J K L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hu : Γ ⊢[PRAAx] rowShape U m zero) (hv : Γ ⊢[PRAAx] rowShape V m zero)
    (h : Γ ⊢[PRAAx] fieldRelations p F A U V c m J K L) :
    Γ ⊢[PRAAx] fieldMaps p F A U V c m J K L := by
  have x := scaled_read F A c m hm hf ha
  have y : Γ ⊢[PRAAx] same (lift (multiplicationMatrix F U m) m) (action F U m) m :=
    represented _ _ _ hm hf hu
  have z : Γ ⊢[PRAAx] same (lift (multiplicationMatrix F V m) m) (action F V m) m :=
    represented _ _ _ hm hf hv
  have xy := move _ _ _ _ _ x y (exchange F A U c m)
  have xz := move _ _ _ _ _ x z (exchange F A V c m)
  have yz := move _ _ _ _ _ y z (commute F U V m)
  have all := simultaneous p (scaled F A c m) (multiplicationMatrix F U m)
    (multiplicationMatrix F V m) m J K L hp xy xz yz h
  have a := change_action (symm x) all.andE₂.andE₁
  have b := change_action (symm y) all.andE₂.andE₂.andE₁
  have d := change_action (symm z) all.andE₂.andE₂.andE₂
  exact .andI all.andE₁ (.andI a (.andI b d))

#print axioms field

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
