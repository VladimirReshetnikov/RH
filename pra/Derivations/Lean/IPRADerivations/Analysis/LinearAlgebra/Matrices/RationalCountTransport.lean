import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountNormalizer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountBlocks

/-! # Transporting raw rows over a flat list of moves

The weight calculation already compares the ordinary masses on
the support of each move. For the value calculation it remains
to identify the raw row there. Index a move by p H + a, so a
single reader suffices for both calculations. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open RationalLevelPrefix (nextRow subst_nextRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f o h d L : PTm 2}
  {V W U T S r K N i a p k H u w x z : PTm n}

def transported (f : PTm 2) (V U r N u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ neg (inst2 f (var 0) (Syn.shift u) ≐ zero) ⟶
    matEq (nextRow (Syn.shift V) (var 0) (Syn.shift N)) (Syn.shift U) one (Syn.shift N))

def transportBlock (f d : PTm 2) (V U r N p H w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    transported f (Syn.shift V) (Syn.shift U) (Syn.shift r) (Syn.shift N)
      (inst2 d (Syn.shift p*Syn.shift H+var 0) (Syn.shift w)))

def transportBlocks (L f d : PTm 2) (V S T k z H r N w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let m := Syn.shift N
    let U := matMul (Syn.shift S)
      (matMul (inst2 L (var 0) (Syn.shift z)) (Syn.shift T) m m m) one m m
    transportBlock f d (Syn.shift V) U (Syn.shift r) m (var 0) (Syn.shift H) (Syn.shift w))

ipra_subst transported [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_matEq,subst_nextRow]
ipra_subst transportBlock [Syn.shift_subst,Syn.subst_shift,subst_transported,subst_inst2]
ipra_subst transportBlocks [Syn.shift_subst,Syn.subst_shift,subst_transportBlock,subst_inst2,subst_matMul]

theorem balancedMove.rawSupport (m : Γ ⊢[PRAAx] balancedMove f o h W r K i u x)
    (t : Γ ⊢[PRAAx] transported f V U r N u) :
    Γ ⊢[PRAAx] rawSupport f o V U r N u x := by
  unfold RationalMatrixAlgebra.rawSupport
  ipra_enter [hj,nz]
  exact .andI ((m.andE₂.allOpen.wk2.impE hj).impE nz).andE₁
    ((t.allOpen.wk2.impE hj).impE nz)

def blockStart : PTm 2 := pairT (var 0*fstT (var 1)) (sndT (var 1))

theorem blockStart_at (d : PTm 2) (p a H w : PTm n) :
    Γ ⊢[PRAAx] inst2 d (p*H+a) w ≐ inst2 (offB d) a (inst2 blockStart p (pairT H w)) := by
  have s : Γ ⊢[PRAAx] inst2 blockStart p (pairT H w) ≐ pairT (p*H) w := by
    ipra_eval! [blockStart,subst_pairT]
  exact ((congrInst2 (offB d) (.eqRefl a) s).eqTrans (inst2_offB_pair d a (p*H) w)).eqSymm

theorem flatBlocks (d : PTm 2) (k H w : PTm n) :
    Γ ⊢[PRAAx] countBlocks (offB d) d blockStart k H (pairT H w) w := by
  unfold countBlocks countBlock
  ipra_enter [_hp,_ha] using [subst_inst2,subst_pairT]
  exact blockStart_at d _ _ _ _

theorem balancedMoves.block (m : Γ ⊢[PRAAx] balancedMoves f o h d W r K i w x)
    (deg : Γ ⊢[PRAAx] inst2 h i x ≐ k*H) (hp : Γ ⊢[PRAAx] lt p k) (ha : Γ ⊢[PRAAx] lt a H) :
    Γ ⊢[PRAAx] balancedMove f o h W r K i (inst2 d (p*H+a) w) x := by
  have b := lt_congr (.eqRefl _) deg.eqSymm (Order.mul_add_lt_mul hp ha)
  ipra_elim m at (p*H+a) with [b] using [balancedMoves,subst_balancedMove,subst_inst2]

theorem transportBlock.normalize (m : Γ ⊢[PRAAx] balancedMoves f o h d W r K i w x)
    (deg : Γ ⊢[PRAAx] inst2 h i x ≐ k*H) (hp : Γ ⊢[PRAAx] lt p k)
    (t : Γ ⊢[PRAAx] transportBlock f d V U r N p H w) :
    Γ ⊢[PRAAx] normalizedOnRows f (offB d) (massQuotient f o V r N x) U H r N
      (inst2 blockStart p (pairT H w)) := by
  apply rawRows.normalize
  unfold rawRows
  ipra_enter [ha] with [m,deg,hp] using [subst_balancedMoves,subst_rawSupport,subst_ap2,
    subst_inst2,subst_pairT]
  have move := balancedMoves.block m deg hp ha
  have values := balancedMove.rawSupport move (t.allOpen.wk.impE ha)
  ipra_rw [← blockStart_at d _ _ _ _] using [subst_rawSupport,subst_ap2]
  exact .andI move.andE₁ values

theorem transportBlocks.factors (m : Γ ⊢[PRAAx] balancedMoves f o h d W r K i w x)
    (deg : Γ ⊢[PRAAx] inst2 h i x ≐ k*H)
    (t : Γ ⊢[PRAAx] transportBlocks L f d V S T k z H r N w) :
    Γ ⊢[PRAAx] normalizedFactors (labelRow f (offB d) blockStart) L f (offB d) blockStart
      (massQuotient f o V r N x) S T k (pairT r (pairT H (pairT H w))) z (pairT H w) H r N := by
  apply labelValues.factors
  unfold labelValues
  ipra_enter [hp] with [m,deg] using [subst_normalizedOnRows,subst_balancedMoves,subst_matMul,
    subst_massQuotient,subst_inst2,subst_pairT]
  exact transportBlock.normalize m deg hp (t.allOpen.wk.impE hp)

#print axioms balancedMove.rawSupport
#print axioms blockStart_at
#print axioms flatBlocks
#print axioms balancedMoves.block
#print axioms transportBlock.normalize
#print axioms transportBlocks.factors

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
