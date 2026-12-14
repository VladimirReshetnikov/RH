import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! The first L labels and powers determine the entire source word list,
including multiplicities and the order of its terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem blocks_congr (p F S H J V K W L : PTm n)
    (hj : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift J) (var 0) ≐ entry (Syn.shift K) (var 0)))
    (hv : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift V) (var 0) ≐ entry (Syn.shift W) (var 0))) :
    Γ ⊢[PRAAx] blocks p F S H J V L ≐ blocks p F S H K W L := by
  unfold blocks
  ipra_induct_upto L using [subst_blockExpansion,subst_initial]
  · ipra_rw [block_expansion_zero,block_expansion_zero]
  · ipra_step [ih,hi] using [subst_blockExpansion,subst_initial]
    have index := hj.allOpen.wk.wk.impE hi
    have base := hv.allOpen.wk.wk.impE hi
    ipra_rw [block_expansion_succ,block_expansion_succ,ih,base,index]
      using [subst_product,subst_power,pw]

theorem source_words_congr (a : FamilyNetwork n) (b d A B A' B' L z : PTm n)
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift A') (var 0)))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift B) (var 0) ≐ entry (Syn.shift B') (var 0))) :
    Γ ⊢[PRAAx] sourceWords a b d A B L z ≐ sourceWords a b d A' B' L z := by
  have same : Γ ⊢[PRAAx] couplingWords a.p d a.Q b a.m a.edges a.forward A B L ≐
      couplingWords a.p d a.Q b a.m a.edges a.forward A' B' L := by
    refine blocks_congr _ _ _ _ _ _ _ _ _ hb ?_
    ipra_enter [hi] using [subst_selectedWords]
    refine (selected_words_at _ _ _ _ _ _ _ _ _ _ hi).eqTrans
      (Prf.eqTrans ?_ (selected_words_at _ _ _ _ _ _ _ _ _ _ hi).eqSymm)
    ipra_rw [ha.allOpen.wk.impE hi] using [subst_gammaWords,subst_entry,pw]
  dsimp only [sourceWords]
  ipra_rw [same] using [subst_product]

#print axioms blocks_congr
#print axioms source_words_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
