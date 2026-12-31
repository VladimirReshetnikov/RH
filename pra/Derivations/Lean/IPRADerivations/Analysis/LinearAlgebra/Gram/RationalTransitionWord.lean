import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransitionLevel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelWord

/-! # A principal level test using one reference frame

Within a collection with a common reference, compare the transitions
to that reference. The test needs no separately supplied action matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalLevelFamily (word subst_word word_bound word_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def levelFactor (Y L : PTm 2) (E a C U h D K x i j : PTm n) :=
  classFactor Y L E a C U h D x i j ⋏ principalLevel Y L U h D K x i j

ipra_subst levelFactor [subst_classFactor,subst_principalLevel]

def levelWord (Y L : PTm 2) (U h D K x i r : PTm n) :=
  word (transitions Y L) U U h K (parameters U h D x i r)

ipra_subst levelWord [subst_word,subst_parameters]

theorem level_word_bound (Y L : PTm 2) (U h D K x i r : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] lt (levelWord Y L U h D K x i r) (pw K (h*(U*U))) :=
  word_bound _ _ _ _ _ _ hk

variable {Y L : PTm 2} {E a C U h D R K x i j r : PTm n}

theorem level_word_iff (hk : Γ ⊢[PRAAx] le one K) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (fj : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x j)
    (fr : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x r)
    (ir : Γ ⊢[PRAAx] classFactor Y L E a C U h D x i r)
    (jr : Γ ⊢[PRAAx] classFactor Y L E a C U h D x j r)
    (rj : Γ ⊢[PRAAx] classFactor Y L E a C U h D x r j) :
    Γ ⊢[PRAAx] Fm.iff (levelWord Y L U h D K x i r ≐ levelWord Y L U h D K x j r)
      (principalLevel Y L U h D K x i j) :=
  (word_iff hk b.andE₂.andE₂.andE₁ b.andE₁ b.andE₂.andE₂.andE₂.andE₂.andE₁
    (regular_transition K ir) (regular_transition K jr)).iffTrans (transition_iff K i b fj fr jr rj)

#print axioms subst_levelFactor
#print axioms subst_levelWord
#print axioms level_word_bound
#print axioms level_word_iff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
