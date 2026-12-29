import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSignatureRecord
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMassList
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitAddress

/-! # A finite list of records indexed by trace signatures and pieces

Each family row has room for every shear piece. Repeated rows and
unused encodings carry coefficient zero. The uniform record program
has valid coefficients even there, since it always uses the polynomial
assigned to the representative. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open Primes (prime)
open PackedRectangle (splitData subst_splitData splitMark subst_splitMark splitKey subst_splitKey
  splitIntegrals subst_splitIntegrals splitRow_lt pieceLimit subst_pieceLimit signatureWeight
  centralUnits subst_centralUnits pieceModulus subst_pieceModulus)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (condVal subst_condVal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F D G B : PTm 2} {p a m L x u i : PTm n}

def splitTerm (G B : PTm 2) (p a m L x u C i w : PTm n) :=
  let b := splitData G B p a m L x i
  let c := condVal (splitMark G p a m L x i w) C scalarZero
  signatureRecord p a m (fstT b) (fstT (sndT b)) (fstT w) (fstT (sndT w)) (sndT (sndT w))
    (splitKey G p a m x i) u c

def splitArgs (p a m L x u C : PTm n) :=
  pairT (pairT (pairT p a) (pairT m L)) (pairT x (pairT u C))

def splitTerms (G B : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let t := sndT (var 1)
  let p := fstT (fstT s)
  let a := sndT (fstT s)
  let m := fstT (sndT s)
  let limit := pieceLimit p a m
  splitTerm G B p a m (sndT (sndT s)) (fstT t) (fstT (sndT t)) (sndT (sndT t))
    (quo (var 0) limit) (rem (var 0) limit)

ipra_subst splitTerm [subst_splitData,subst_splitMark,subst_condVal,subst_scalarZero,
  subst_signatureRecord,subst_fstT,subst_sndT,subst_splitKey]
ipra_subst splitArgs [subst_pairT]

theorem splitTerms_at (G B : PTm 2) (p a m L x u C v : PTm n) :
    let b := pieceLimit p a m
    Γ ⊢[PRAAx] inst2 (splitTerms G B) v (splitArgs p a m L x u C) ≐
      splitTerm G B p a m L x u C (quo v b) (rem v b) := by
  ipra_eval! [splitTerms,splitArgs,subst_splitTerm,subst_pieceLimit,subst_ap2]

theorem splitTerm_valid (C w : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (c : Γ ⊢[PRAAx] centralUnits D (pieceModulus p a) m u)
    (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] massValid F (unitDensity (signatureWeight D)) p m (splitTerm G B p a m L x u C i w) :=
  signatureRecord_valid (a := a) _ _ _ _ _ hp hm (splitIntegrals.atIndex h hi) c

theorem splitTerms_valid (C : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (c : Γ ⊢[PRAAx] centralUnits D (pieceModulus p a) m u) :
    Γ ⊢[PRAAx] massList F (unitDensity (signatureWeight D)) (splitTerms G B) p m
      (L * pieceLimit p a m) (splitArgs p a m L x u C) := by
  unfold massList
  ipra_enter [hv] with [hp,hm,h,c] using [Fermat.subst_prime,subst_splitIntegrals,subst_centralUnits,
    subst_pieceModulus,subst_pieceLimit,subst_splitArgs,subst_massValid,subst_inst2]
  ipra_rw [splitTerms_at] using [subst_massValid]
  exact splitTerm_valid _ _ hp hm h c (splitRow_lt hv)

#print axioms splitTerms_at
#print axioms splitTerm_valid
#print axioms splitTerms_valid

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
