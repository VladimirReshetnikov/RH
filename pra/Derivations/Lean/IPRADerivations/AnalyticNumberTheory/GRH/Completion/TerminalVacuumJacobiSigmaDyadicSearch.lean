import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicRemainder

/-! Compute the first integral multiple along the doubling orbit by bounded search over signed remainders. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicSearch

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open TerminalVacuumJacobiSigmaDoubleClock (times)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean remainder quotient)
open TerminalVacuumSignedPhaseMod (same_residue)
open TerminalVacuumJacobiSigmaHalfWave (midway)
open private reduced_natural from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
open TerminalVacuumJacobiSigmaDyadicRemainder (residue_zero multiple detect)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)
open TerminalVacuumJacobiSigmaDoubleClock (subst_times)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (N : PTm n) (a : ZT n) := pairT N (pairT a.pos a.neg)
def digit (i N x y : PTm n) := remainder (times i ⟨x,y⟩) N
def body : PTm 2 := digit (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))
def first (N T : PTm n) (a : ZT n) := Search.mu body (succ T) (data N a)
def previous (N T : PTm n) (a : ZT n) := pred (first N T a)
def killed (N T : PTm n) (a : ZT n) := remainder (times T a) N ≐ zero
@[simp] theorem subst_digit {m : ℕ} (σ : Fin n → PTm m) (i N x y : PTm n) :
    Syn.subst σ (digit i N x y) = digit (Syn.subst σ i) (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [digit,subst_remainder,subst_times]
  rfl
ipra_subst killed

theorem read (i N : PTm n) (a : ZT n) :
    Γ ⊢[PRAAx] inst2 body i (data N a) ≐ remainder (times i a) N := by
  change Γ ⊢[PRAAx] inst2 body i (data N a) ≐ digit i N a.pos a.neg
  simp only [inst2,body,subst_digit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (digit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl i,(by ipra_pair_simp using [data]),(by ipra_pair_simp using [data]),
      (by ipra_pair_simp using [data])] using [subst_digit]

theorem found (N T : PTm n) (a : ZT n) (h : Γ ⊢[PRAAx] killed N T a) :
    Γ ⊢[PRAAx] killed N (first N T a) a ⋏ le (first N T a) T := by
  have q := Search.search_found (f := body) ((read T N a).eqTrans h) (le_refl (succ T))
  exact .andI ((read _ N a).eqSymm.eqTrans q.andE₂.andE₁) q.andE₂.andE₂

theorem before (N T i : PTm n) (a : ZT n) (hi : Γ ⊢[PRAAx] lt i (first N T a)) :
    Γ ⊢[PRAAx] neg (killed N i a) :=
  .impI ((Search.search_minimal (f := body) hi.wk).impE ((read i N a).eqTrans Prf.hyp0))

theorem change_index (N i j : PTm n) (a : ZT n) (e : Γ ⊢[PRAAx] i ≐ j)
    (h : Γ ⊢[PRAAx] killed N i a) :
    Γ ⊢[PRAAx] killed N j a := by
  have k : Γ ⊢[PRAAx] digit j N a.pos a.neg ≐ digit i N a.pos a.neg := by
    ipra_congr (digit (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [e.eqSymm,.eqRefl N,.eqRefl a.pos,.eqRefl a.neg] using [subst_digit]
  exact k.eqTrans h

#print axioms subst_digit
#print axioms read
#print axioms found
#print axioms before
#print axioms change_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDyadicSearch
