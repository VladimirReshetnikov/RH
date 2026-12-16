import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAnchor

/-! # Refining the first frame key by the complement residue -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 10800

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameWords

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open FrameColors (args)

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameWords} {i k x b n j f z : PTm q}

def secondPrefix (C : FrameWords) : PTm 2 := pairT C.prefix C.colors.residue

theorem second_prefix_at (C : FrameWords) (i z : PTm q) :
    inst2 C.secondPrefix i z = pairT (inst2 C.prefix i z) (inst2 C.colors.residue i z) := by
  simp only [secondPrefix,inst2,subst_pairT]

theorem second_prefix_same (eq : Γ ⊢[PRAAx] C.colors.same i k z) :
    Γ ⊢[PRAAx] inst2 C.secondPrefix i z ≐ inst2 C.secondPrefix k z := by
  rw [second_prefix_at,second_prefix_at]
  exact Common.congrPairT (prefix_same eq) eq.andE₂.andE₂.andE₂.andE₁

theorem second_prefix_read (hb : Γ ⊢[PRAAx] le (num 9) b)
    (eq : Γ ⊢[PRAAx] inst2 C.secondPrefix i (args x b n j f) ≐ inst2 C.secondPrefix k (args x b n j f)) :
    Γ ⊢[PRAAx] inst2 C.prefix i (args x b n j f) ≐ inst2 C.prefix k (args x b n j f) ⋏
      ResidueWords.agree C.residue n (pairT i x) (pairT k x) (pw (index b n f) j) := by
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_le!) hb
  have Q : Γ ⊢[PRAAx] le one (index b n f) := pw_one_le pos _
  rw [second_prefix_at,second_prefix_at] at eq
  have res := (snd_pair _ _).eqSymm.eqTrans eq.sndE
  exact .andI ((fst_pair _ _).eqSymm.eqTrans eq.fstE)
    (ResidueWords.agree_of_code (pw_one_le Q j) ((residue_at C i x b n j f).eqSymm.eqTrans
      (res.eqTrans (residue_at C k x b n j f))))

#print axioms second_prefix_same
#print axioms second_prefix_read

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameWords
