import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameWordBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameWordRead


/-! # Count a filtered list by short columns and residue agreement

The separation hypothesis compares actual columns and individual
congruences. Keep the equality of the colors for selecting a common
representative by bounded search. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 10800

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.ResidueWords (code code_lt same_digit same_rem subst_code)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open FrameColors (args subst_args mask mask_at radius subst_radius)

open LeanProofs.IPRA.Foundations.ResidueWords (agree_of_code)
open LeanProofs.IPRA.Foundations
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
namespace FrameWords

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameWords} {K : PTm 2}
variable {G N i k x b n j f : PTm q}


def bounded (C : FrameWords) (K : PTm 2) (N x G b n f : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.near (var 0) (Syn.shift x) (Syn.shift G) (Syn.shift b) (Syn.shift n) (Syn.shift f))

def isolated (C : FrameWords) (K : PTm 2) (N x b n j f i : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.colors.same (Syn.shift i) (var 0) (args (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f)) ⟶
    C.matchesFrame (Syn.shift i) (var 0) (Syn.shift x) (Syn.shift b) (Syn.shift n)
      (Syn.shift j) (Syn.shift f) ⟶ Syn.shift i ≐ var 0)

def separates (C : FrameWords) (K : PTm 2) (N x b n j f : PTm q) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 K (var 0) (Syn.shift x) ≐ zero) ⟶
    C.isolated K (Syn.shift N) (Syn.shift x) (Syn.shift b) (Syn.shift n) (Syn.shift j)
      (Syn.shift f) (var 0))

def realized (C : FrameWords) (K : PTm 2) (N x G b n j f : PTm q) :=
  C.ranks K N x n ⋏ C.bounded K N x G b n f ⋏ C.separates K N x b n j f

ipra_subst bounded [Syn.shift_subst,Syn.subst_shift,subst_near]
ipra_subst isolated [Syn.shift_subst,Syn.subst_shift,FrameColors.subst_same,subst_args,subst_matchesFrame]
ipra_subst separates [Syn.shift_subst,Syn.subst_shift,subst_isolated]
ipra_subst realized [subst_ranks,subst_bounded,subst_separates]

theorem near_at (ok : Γ ⊢[PRAAx] C.bounded K N x G b n f)
    (hi : Γ ⊢[PRAAx] lt i N) (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero)) :
    Γ ⊢[PRAAx] C.near i x G b n f := by
  ipra_elim ok at i with [hi,on] using [bounded,subst_near]

theorem unique (sep : Γ ⊢[PRAAx] C.separates K N x b n j f)
    (hi : Γ ⊢[PRAAx] lt i N) (on : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hk : Γ ⊢[PRAAx] lt k N) (yes : Γ ⊢[PRAAx] neg (inst2 K k x ≐ zero))
    (colors : Γ ⊢[PRAAx] C.colors.same i k (args x b n j f))
    (e : Γ ⊢[PRAAx] C.matchesFrame i k x b n j f) : Γ ⊢[PRAAx] i ≐ k := by
  ipra_specialize sep at i as u with [hi,on] using [separates,subst_isolated]
  ipra_elim u at k with [hk,yes,colors,e] using [isolated,FrameColors.subst_same,subst_args,subst_matchesFrame]

theorem separate (sg : Γ ⊢[PRAAx] symmetric G (two*f)) (pg : Γ ⊢[PRAAx] positivePivots G (two*f))
    (ig : Γ ⊢[PRAAx] integerMatrix G (two*f)) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n)
    (ok : Γ ⊢[PRAAx] C.bounded K N x G b n f)
    (sep : Γ ⊢[PRAAx] C.separates K N x b n j f) :
    Γ ⊢[PRAAx] C.colors.separates (mask K) N (args x b n j f) := by
  unfold FrameColors.separates
  ipra_enter [hi,on] with [sg,pg,ig,hb,hf,hn,ok,sep] using [FrameColors.subst_isolated,
    subst_args,subst_symmetric,subst_positivePivots,subst_integerMatrix,subst_bounded,subst_separates]
  unfold FrameColors.isolated
  ipra_enter [hk,yes,e] with [hi,on,sg,pg,ig,hb,hf,hn,ok,sep] using [FrameColors.subst_same,
    subst_args,subst_symmetric,subst_positivePivots,subst_integerMatrix,subst_bounded,subst_separates]
  ipra_rw [mask_at] at on
  ipra_rw [mask_at] at yes
  exact unique sep hi on hk yes e (read sg pg ig hb hf hn (near_at ok hi on) (near_at ok hk yes) e)

theorem count (sg : Γ ⊢[PRAAx] symmetric G (two*f)) (pg : Γ ⊢[PRAAx] positivePivots G (two*f))
    (ig : Γ ⊢[PRAAx] integerMatrix G (two*f)) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n)
    (fp : Γ ⊢[PRAAx] le one f) (nb : Γ ⊢[PRAAx] le n b)
    (ok : Γ ⊢[PRAAx] C.realized K N x G b n j f) :
    Γ ⊢[PRAAx] le (FilteredEnumeration.rank K N x) (pw b (frameExponent n j f)) := by
  unfold realized at ok
  ipra_rcases ok as ⟨r,bound,sep⟩
  have h := FrameColors.rank_le (valid j hb fp nb r) (separate sg pg ig hb hf hn bound sep)
  exact le_trans (le_congr (FrameColors.rank_mask K N x b n j f) (.eqRefl _) h)
    (FrameList.capacity_le j f (le_trans (by ipra_le!) hb) hn)

#print axioms separate
#print axioms count

end FrameWords
end LeanProofs.IPRA.Analysis.RationalLatticeBox
