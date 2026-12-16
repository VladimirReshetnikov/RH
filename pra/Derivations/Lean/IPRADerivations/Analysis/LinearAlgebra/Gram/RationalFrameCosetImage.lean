import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRelativeInjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetDecoder
import IPRADerivations.Foundations.FilteredImageBound

/-! # Relative keys send retained matrices into the membership filter -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn.CosetTable

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration
open RationalLatticeBox (rectKey subst_rectKey rectKey_lt)
open RationalMatrixAlgebra (identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X M q ctx W G : PTm n} {S : PTm 2}

def relativeProgram : PTm 2 :=
  relativeKey (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (var 0)

def memberContext : PTm 1 := sndT (sndT (sndT (var 0)))

theorem memberContext_at (X M q ctx : PTm n) :
    Γ ⊢[PRAAx] inst1 memberContext (arg X M q ctx) ≐ ctx := by
  simp only [inst1,memberContext,arg,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  exact (snd_pair X (pairT M (pairT q ctx))).sndE.sndE

theorem relativeProgram_at (k X M q ctx : PTm n) :
    Γ ⊢[PRAAx] inst2 relativeProgram k (arg X M q ctx) ≐ relativeKey X M q k := by
  simp only [inst2,relativeProgram,arg,subst_relativeKey,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) X (pairT M (pairT q ctx))
  ipra_congr (relativeKey (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair X (pairT M (pairT q ctx)),tail.fstE,tail.sndE.fstE,.eqRefl k]
    using [subst_relativeKey]

theorem canonical_keep_at (S : PTm 2) (k X M q ctx : PTm n) :
    Γ ⊢[PRAAx] inst2 (canonical S).keep k (arg X M q (parameters M q ctx)) ≐
      inst2 S (relativeKey X M q k) (parameters M q ctx) := by
  refine (keep_at (canonical S) k X M q (parameters M q ctx)).eqTrans ?_
  ipra_rw [canonical_at S _ _ _ _] using [subst_inst2,subst_rectKey,subst_transition]

theorem relative_keep_at (S : PTm 2) (k X M q ctx : PTm n) :
    Γ ⊢[PRAAx] inst2 (canonical S).keep k (arg X M q (parameters M q ctx)) ≐
      inst2 S (inst2 relativeProgram k (arg X M q (parameters M q ctx))) (parameters M q ctx) := by
  refine (canonical_keep_at S k X M q ctx).eqTrans ?_
  ipra_congr (inst2 S (var 0) (var 1) : PTm 2)
    with [(relativeProgram_at k X M q (parameters M q ctx)).eqSymm,
      .eqRefl (parameters M q ctx)] using [subst_inst2]

theorem maps_members (S : PTm 2) (X M q ctx N : PTm n) :
    Γ ⊢[PRAAx] mapsInto (canonical S).keep S relativeProgram N
      (arg X M q (parameters M q ctx)) (parameters M q ctx) := by
  unfold mapsInto
  ipra_enter [_hi,a,z] using [subst_arg,subst_parameters,subst_inst2]
  exact a.impE ((relative_keep_at S _ _ _ _ _).eqTrans z)

#print axioms maps_members

end LeanProofs.IPRA.Analysis.RationalSplitColumn.CosetTable
