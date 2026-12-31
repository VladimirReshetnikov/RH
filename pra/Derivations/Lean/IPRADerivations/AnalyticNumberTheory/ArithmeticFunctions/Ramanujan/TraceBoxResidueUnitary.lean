import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxFixedFrame
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxResidueMatrix
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxUnitaryResidues

/-! # Testing two residue words without a prime loop

The word readers ignore the prime parameter. Compare them with
their value at zero and lift the constant-column identities to
the whole modulus by the Chinese remainder theorem. -/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (frameArgs diagonalArgs frame_tests_restrict)
open LeanProofs.IPRA.QBody (rectMod congr_of_eq qt_trans qt_symm)
open ModularArithmetic.PrimePowerCRT (part_positive part_dvd subst_primePart)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reader_mod (w : PTm 2) (T P U V a K b c M d p q : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) :
    let v := translatedFrame T P U V a K (pairT b c)
    Γ ⊢[PRAAx] rectMod (residueReader w) (residueReader w) d M (phi P) (pairT p v) (pairT q v) := by
  intro v
  unfold rectMod
  ipra_enter [_hi,_hj] with [hd] using [v,translatedFrame,frameArgs,diagonalArgs,subst_pairT,phi]
  ipra_scope [i,j] sh Δ shifting [T,P,U,V,a,K,b,c,p,q]
  exact congr_of_eq hd (qt_trans (residue_reader w T' P' U' V' a' K' b' c' p' i j)
    (qt_symm (residue_reader w T' P' U' V' a' K' b' c' q' i j)))

def readerTests (T P U V a L H K b c d p : PTm n) :=
  pairTests residueLeft residueRight (ZT.ofNat L*ZT.ofNat L) (ZT.ofNat H*ZT.ofNat H)
    T P U V (diagonalArgs T a K (pairT b c)) d p

ipra_subst readerTests [subst_pairTests,ZT.subst_mul,ZT.subst_ofNat,diagonalArgs,subst_pairT]

theorem reader_tests_at (T P U V a L H K b c d p q : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] readerTests T P U V a L H K b c d p) :
    Γ ⊢[PRAAx] readerTests T P U V a L H K b c d q :=
  pair_tests_mod residueLeft residueRight residueLeft residueRight _ _ T P U V _ _ d p q hd hp
    (reader_mod (var 0) T P U V a K b c _ d p q hd)
    (reader_mod (var 1) T P U V a K b c _ d p q hd) h

theorem reader_tests_iff (T P U V a L H K b c : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (unitaryFactors residueLeft residueRight T P U V a L H K (pairT b c))
      (readerTests T P U V a L H K b c K zero) := by
  refine .iffI ?_ ?_
  · ipra_enter [h] with [hk,hp]
    have t := unitary_of_factors _ _ _ _ _ _ _ _ _ _ _ hk h
    refine fixed_tests _ _ _ _ _ _ _ _ _ _ _ K zero hk ?_
    ipra_enter [_hl,hr] with [hp] using
      [frameArgs,diagonalArgs,subst_pairT,subst_primePart,liftZ,ZT.subst_mul,ZT.subst_ofNat]
    have u := t.allImpOpen
    simp only [List.map_cons,Fm.shift,Syn.shift,subst_unitaryFactors,translatedFrame,frameArgs,
      diagonalArgs,subst_pairT,liftZ,ZT.subst_mul,ZT.subst_ofNat] at u
    exact reader_tests_at _ _ _ _ _ _ _ _ _ _ _ _ zero hp (part_positive _ _ hr) (u.wk.impE hr)
  · ipra_enter [h] with [hk,hp]
    unfold unitaryFactors frameFactors
    ipra_enter [_hl,hr,_hd] with [h,hk,hp] using
      [subst_readerTests,translatedFrame,frameArgs,diagonalArgs,subst_pairT,subst_primePart,liftZ]
    exact reader_tests_at _ _ _ _ _ _ _ _ _ _ _ zero _ hp (part_positive _ _ hr)
      (frame_tests_restrict _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk (part_dvd _ _) h)

#print axioms reader_mod
#print axioms subst_readerTests
#print axioms reader_tests_at
#print axioms reader_tests_iff

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
