import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAmbientEquivalence

/-! # One extension of a level action for all admissible frames

Keep the larger space, its action and test, and the original inclusion
and retraction fixed. The second embedding and retraction can be chosen
for each shear candidate. No list of polynomials occurs in this condition. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis.RationalMatrixFamilies (ambientPair subst_ambientPair)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A H F : PTm 2}
  {p a m h z l d y w S C T D V J K s v W R j : PTm n}

def frameExtension (A H : PTm 2) (p a m h z l d y w S C V J T D : PTm n) :=
  ambientAction A H p a m h z l d y w S C T D ⋏
  levelSplittings H p a m h z l d w S C T D ⋏ ambientPair d l S C T D J V V

def admitsFrame (A H : PTm 2) (p a m h z l d y w S C V J : PTm n) :=
  Fm.ex (frameExtension A H (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift h)
    (Syn.shift z) (Syn.shift l) (Syn.shift d) (Syn.shift y) (Syn.shift w) (Syn.shift S)
    (Syn.shift C) (Syn.shift V) (Syn.shift J) (fstT (var 0)) (sndT (var 0)))

def levelExtension (A H : PTm 2) (p a m h l d y w S C V J : PTm n) :=
  let P := Syn.shift p
  let K := Syn.shift a
  let M := Syn.shift m
  let z := fstT (var 0)
  Fm.all (lt z (shearCandidateSize P K (K+one) M) ⟶
    shearCandidate P K (K+one) (sndT (var 0)) M z ⟶
    admitsFrame A H P K M (Syn.shift h) z (Syn.shift l) (Syn.shift d) (Syn.shift y)
      (Syn.shift w) (Syn.shift S) (Syn.shift C) (Syn.shift V) (Syn.shift J))

ipra_subst frameExtension [subst_ambientAction,subst_levelSplittings,subst_ambientPair]
ipra_subst admitsFrame [Syn.shift_subst,Syn.subst_shift,subst_frameExtension,subst_fstT,subst_sndT]
ipra_subst levelExtension [Syn.shift_subst,Syn.subst_shift,subst_shearCandidateSize,
  subst_shearCandidate,subst_fstT,subst_sndT,subst_admitsFrame]

theorem admitsFrame.of_extension (u : Γ ⊢[PRAAx] frameExtension A H p a m h z l d y w S C V J T D) :
    Γ ⊢[PRAAx] admitsFrame A H p a m h z l d y w S C V J := by
  unfold admitsFrame
  ipra_witness (pairT T D) using [subst_frameExtension,subst_fstT,subst_sndT]
  ipra_rw [fst_pair,snd_pair] using [subst_frameExtension]
  exact u

theorem levelExtension.atCandidate (u : Γ ⊢[PRAAx] levelExtension A H p a m h l d y w S C V J)
    (hz : Γ ⊢[PRAAx] lt z (shearCandidateSize p a (a+one) m))
    (g : Γ ⊢[PRAAx] shearCandidate p a (a+one) K m z) :
    Γ ⊢[PRAAx] admitsFrame A H p a m h z l d y w S C V J := by
  ipra_specialize u at (pairT z K) as row using [levelExtension,subst_shearCandidateSize,
    subst_shearCandidate,subst_fstT,subst_sndT,subst_admitsFrame]
  ipra_rw [fst_pair,snd_pair] at row using [subst_shearCandidate,subst_admitsFrame]
  exact (row.impE hz).impE g

theorem levelExtension.atPiece (u : Γ ⊢[PRAAx] levelExtension A H p a m h l d y w S C V J)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W R j) :
    Γ ⊢[PRAAx] admitsFrame A H p a m h z l d y w S C V J := by
  have pick := c.andE₂.andE₂.andE₁
  unfold polynomialChoice at pick
  have g := shearChoice_hit (lt_congr pick.eqSymm (.eqRefl _) c.andE₂.andE₁)
  ipra_rw [pick] at g using [subst_shearCandidate]
  exact levelExtension.atCandidate u c.andE₂.andE₁ g

#print axioms admitsFrame.of_extension
#print axioms levelExtension.atCandidate
#print axioms levelExtension.atPiece

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
