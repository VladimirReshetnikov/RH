import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDualLookup

/-! Fourier inversion from two finite geometric conditions. The
free matrices pair to zero with the listed support, and every
bounded tuple pairing to zero with all of them is found by the
support lookup. No distinctness assumption on the dual list. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (args subst_args)
open SpreadClassMass (unitPhase subst_unitPhase)
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (natScale subst_natScale)
open GaussianRationalHorner (qzero subst_qzero)
open SpreadKrylov (cut subst_cut cut_before cut_after)
open GaussianRationalNaturalScale (natScale_as_product)
open GaussianRationalSyntheticDivision (qmul_zero_right)
open GaussianRationalNaturalScale (natScale_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def perpendicular (D J : PTm 3) (p N s m q z : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift m)) ⟶
    annihilates J (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift q)
      (layout D (Syn.shift p) (Syn.shift N) (Syn.shift s) (var 0) (Syn.shift z)) (Syn.shift z))

def detectsOutside (D J : PTm 3) (E : PTm 2) (p N s m q z : PTm n) :=
  Fm.all (lt (var 0) (volume (Syn.shift p) (Syn.shift N) (Syn.shift s)) ⟶
    annihilates J (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift q) (var 0) (Syn.shift z) ⟶
    lt (lookupAt D E (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift m) (var 0) (Syn.shift z))
      (pw (Syn.shift p) (Syn.shift m)))

ipra_subst perpendicular [Syn.subst_shift,Syn.shift_subst]
ipra_subst detectsOutside [Syn.subst_shift,Syn.shift_subst]

theorem dual_outside (D J : PTm 3) (E : PTm 2) (p N s m q a B z : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt a (volume p N s))
    (test : Γ ⊢[PRAAx] detectsOutside D J E p N s m q z)
    (miss : Γ ⊢[PRAAx] le (pw p m) (lookupAt D E p N s m a z)) :
    Γ ⊢[PRAAx] fourier (dualCode J) p N s a (pw p q) (payload p N s m B z) ≐ qzero := by
  ipra_cases (eq_or_ne (fourier (dualCode J) p N s a (pw p q) (payload p N s m B z)) qzero)
    as [hz,nz] with [f,ha,test,miss]
  · exact hz
  · have u := dual_support _ _ _ _ _ _ _ _ _ f nz
    ipra_specialize test at a as h with [ha,u]
      using [detectsOutside,subst_volume,subst_annihilates,subst_lookupAt]
    exact lt_irrefl _ _ (le_trans h miss)

theorem dual_invert_at (D J : PTm 3) (E : PTm 2) (p N s m q a B z d : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (perp : Γ ⊢[PRAAx] perpendicular D J p N s m q z)
    (test : Γ ⊢[PRAAx] detectsOutside D J E p N s m q z)
    (ha : Γ ⊢[PRAAx] lt a (volume p N s)) (h : Γ ⊢[PRAAx] belongs p N s (affine p N s a)) :
    Γ ⊢[PRAAx] fourier (dualCode J) p N s a (pw p q) (payload p N s m B z) ≐
      natScale (pw p q) (inst2 (extension D E) (affineRank p N s a) (pairT d (layoutData p N s m B z))) := by
  refine Prf.eqTrans ?_ (natScale_congr (.eqRefl _) (read_extension D E p N s m a B z d f ha h).eqSymm)
  let i := lookupAt D E p N s m a z
  ipra_cases (lt_or_le i (pw p m)) as [hit,miss] with [f,ha,perp,test]
  · ipra_specialize perp at i as e with [hit] using [perpendicular,subst_annihilates,subst_layout]
    ipra_rw [recover_argument D E p N s m z a f ha hit] at e using [subst_annihilates]
    exact (dual_constant _ _ _ _ _ _ _ _ _ f.andE₁ e).eqTrans
      (natScale_congr (.eqRefl _) (cut_before _ _ hit).eqSymm)
  · refine (dual_outside D J E p N s m q a B z f ha test miss).eqTrans (Prf.eqSymm ?_)
    exact (natScale_congr (.eqRefl _) (cut_after _ _ miss)).eqTrans
      ((natScale_as_product _ _).eqTrans (qmul_zero_right _))

theorem dual_inversion (D J : PTm 3) (E : PTm 2) (p N s m q B z d : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (perp : Γ ⊢[PRAAx] perpendicular D J p N s m q z)
    (test : Γ ⊢[PRAAx] detectsOutside D J E p N s m q z) :
    Γ ⊢[PRAAx] inversion (dualCode J) (extension D E) p N s (pw p q)
      (payload p N s m B z) (pairT d (layoutData p N s m B z)) := by
  unfold inversion
  ipra_enter [ha,h] with [f,perp,test] using [subst_field,subst_perpendicular,subst_detectsOutside,
    subst_volume,subst_belongs,subst_affine,subst_fourier,subst_natScale,subst_affineRank,
    subst_payload,subst_layoutData]
  exact dual_invert_at _ _ _ _ _ _ _ _ _ _ _ _ f perp test ha h

#print axioms dual_outside
#print axioms dual_invert_at
#print axioms dual_inversion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
