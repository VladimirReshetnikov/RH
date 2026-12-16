import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOutputPairs

/-! # Use each pair weight only at its designated output and piece

The output and piece select the available weights. Within that
selection two further indices specify the paired matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (cell)
open RationalClearedSums (subst_splitMass)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag X L R out link W : PTm 2} {H s N K J a b u l z x y r i : PTm n}

def available (out link W : PTm 2) := cell link (cell out W)

def address (i j u l y : PTm n) := pairT j (pairT l (pairT i (pairT u y)))

ipra_subst address

def assigned (mixed : Bool) (tag X L R out link W : PTm 2) (H s N K J a b u l z x y r i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    (let test := activePairs mixed tag X L R (available out link W) (Syn.shift H) (Syn.shift H)
      (Syn.shift s) (Syn.shift N) (Syn.shift J) (Syn.shift a) (Syn.shift b)
      (pairT (Syn.shift i) (Syn.shift z)) (pairT (Syn.shift i) (Syn.shift x))
      (address (Syn.shift i) (var 0) (Syn.shift u) (Syn.shift l) (Syn.shift y)) (Syn.shift r) (var 0)
    if mixed then test else neg (var 0 ≐ zero) ⟶ test))

theorem subst_assigned {m : ℕ} (σ : Fin n → PTm m) (mixed : Bool)
    (tag X L R out link W : PTm 2) (H s N K J a b u l z x y r i : PTm n) :
    (assigned mixed tag X L R out link W H s N K J a b u l z x y r i).subst σ =
      assigned mixed tag X L R out link W (Syn.subst σ H) (Syn.subst σ s) (Syn.subst σ N)
        (Syn.subst σ K) (Syn.subst σ J) (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ u)
        (Syn.subst σ l) (Syn.subst σ z) (Syn.subst σ x) (Syn.subst σ y) (Syn.subst σ r) (Syn.subst σ i) := by
  cases mixed <;> simp [assigned,Fm.subst,neg,subst_activePairs,subst_address,
    Syn.shift_subst,Syn.subst_shift,subst_pairT]

theorem square_assigned (h : Γ ⊢[PRAAx] assigned false tag X L R out link W H s N K J a b u l z x y r i) :
    Γ ⊢[PRAAx] squareBounds out link W (byOutput tag X) J K i u l y r H s (groupData N s z x) := by
  unfold squareBounds
  ipra_enter [hj,ne] using [subst_groupData,subst_splitMass]
  exact square_pairs ((h.allOpen.wk.wk.impE hj).impE ne)

theorem signed_assigned (cover : Γ ⊢[PRAAx] covers tag N K (pairT i z))
    (h : Γ ⊢[PRAAx] assigned true tag X L R out link W H s N K J a b u l z x y r i) :
    let F := byOutput tag X
    let w := groupData N s z x
    Γ ⊢[PRAAx] signedBounds out link W (pieceSum F) F J K i u l y r H s (sumData s K w) w := by
  intro F w
  unfold signedBounds F w
  ipra_enter [hj] with [cover] using [subst_covers,subst_groupData,subst_sumData,subst_splitMass,subst_crossValue]
  exact signed_pairs cover (h.allOpen.wk.impE hj)

#print axioms square_assigned
#print axioms signed_assigned

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
