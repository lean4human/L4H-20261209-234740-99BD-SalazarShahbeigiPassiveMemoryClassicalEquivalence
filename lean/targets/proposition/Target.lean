import Mathlib

open scoped BigOperators ComplexOrder Kronecker MatrixOrder

abbrev PassiveMemory.Mat (ι : Type*) := Matrix ι ι ℂ

/-- A density state is positive semidefinite and has trace one. -/
def PassiveMemory.DensityState (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  {ρ : CStarMatrix ι ι ℂ // 0 ≤ ρ ∧ Matrix.trace ρ = 1}

noncomputable def PassiveMemory.stateMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : PassiveMemory.DensityState ι) : PassiveMemory.Mat ι :=
  CStarMatrix.ofMatrix.symm ρ.1

/-- A finite Kraus family with the trace-preserving normalization. -/
def PassiveMemory.KrausChannel (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Σ n : ℕ, {K : Fin n → PassiveMemory.Mat ι // (∑ a, (K a).conjTranspose * K a) = 1}

noncomputable def PassiveMemory.act {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : PassiveMemory.KrausChannel ι) :
    PassiveMemory.Mat ι →ₗ[ℂ] PassiveMemory.Mat ι :=
  ∑ a : Fin E.1,
    { toFun := fun X => E.2.1 a * X * (E.2.1 a).conjTranspose
      map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' c X := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }

noncomputable def PassiveMemory.memoryMarginal {d r : ℕ}
    (X : PassiveMemory.Mat (Fin d × Fin r)) : PassiveMemory.Mat (Fin r) :=
  fun a b => ∑ i : Fin d, X (i, a) (i, b)

noncomputable def PassiveMemory.systemMarginal {d r : ℕ}
    (X : PassiveMemory.Mat (Fin d × Fin r)) : PassiveMemory.Mat (Fin d) :=
  fun i k => ∑ a : Fin r, X (i, a) (k, a)

/-- The action of the system channel tensored with the memory identity, on matrix units. -/
noncomputable def PassiveMemory.withMemory {d r : ℕ} (E : PassiveMemory.KrausChannel (Fin d))
    (X : PassiveMemory.Mat (Fin d × Fin r)) : PassiveMemory.Mat (Fin d × Fin r) :=
  fun (i, a) (k, b) =>
    ∑ j : Fin d, ∑ l : Fin d, ∑ c : Fin r, ∑ e : Fin r,
      PassiveMemory.act E (Matrix.single j l 1) i k *
        Matrix.single c e (1 : ℂ) a b * X (j, c) (l, e)

/-- The channel induced by the preparation, encoding, system channel, and decoding in Eq. (9). -/
noncomputable def PassiveMemory.implemented {d r : ℕ}
    (τ : PassiveMemory.DensityState (Fin r))
    (Nen Nde : PassiveMemory.KrausChannel (Fin d × Fin r))
    (E : PassiveMemory.KrausChannel (Fin d)) (X : PassiveMemory.Mat (Fin d)) :
    PassiveMemory.Mat (Fin d) :=
  PassiveMemory.systemMarginal (PassiveMemory.act Nde (PassiveMemory.withMemory E
    (PassiveMemory.act Nen (Matrix.kronecker X (PassiveMemory.stateMatrix τ)))))

/-- The normalized Choi matrix with output index first, as in Eq. (2). -/
noncomputable def PassiveMemory.choi (d : ℕ)
    (F : PassiveMemory.Mat (Fin d) → PassiveMemory.Mat (Fin d)) :
    PassiveMemory.Mat (Fin d × Fin d) :=
  (d : ℂ)⁻¹ • (fun (i, j) (k, l) => F (Matrix.single j l 1) i k :
    PassiveMemory.Mat (Fin d × Fin d))

def PassiveMemory.Gram {ι : Type*} [Fintype ι] (C : PassiveMemory.Mat ι) : Prop :=
  C.PosSemidef ∧ ∀ i, C i i = 1

def PassiveMemory.DephasingGram {d : ℕ} (C : PassiveMemory.Mat (Fin d × Fin d)) : Prop :=
  PassiveMemory.Gram C ∧ ∀ i k j l : Fin d, C (i, j) (i, l) = C (k, j) (k, l)

/-- Definition 2 of the paper, with independence expressed as equality for every pair of inputs. -/
def PassiveMemory.Passive {d r : ℕ} (τ : PassiveMemory.DensityState (Fin r))
    (Nen : PassiveMemory.KrausChannel (Fin d × Fin r)) : Prop :=
  ∀ ρ σ : PassiveMemory.DensityState (Fin d),
    PassiveMemory.memoryMarginal (PassiveMemory.act Nen
      (Matrix.kronecker (PassiveMemory.stateMatrix ρ) (PassiveMemory.stateMatrix τ))) =
    PassiveMemory.memoryMarginal (PassiveMemory.act Nen
      (Matrix.kronecker (PassiveMemory.stateMatrix σ) (PassiveMemory.stateMatrix τ)))

/-- The classical decomposition of Proposition 1(ii) in arbitrary finite dimension. -/
def PassiveMemory.ClassicalGram {d : ℕ} (C : PassiveMemory.Mat (Fin d × Fin d)) : Prop :=
  ∃ (n : ℕ) (q : Fin n → ℝ) (P Q : Fin n → PassiveMemory.Mat (Fin d)),
    (∀ a, 0 ≤ q a) ∧ (∑ a, q a) = 1 ∧
    (∀ a, PassiveMemory.Gram (P a) ∧ PassiveMemory.Gram (Q a)) ∧
    C = ∑ a, q a • Matrix.kronecker (P a) (Q a)

def PassiveMemory.Implements {d r : ℕ} (τ : PassiveMemory.DensityState (Fin r))
    (Nen Nde : PassiveMemory.KrausChannel (Fin d × Fin r))
    (C : PassiveMemory.Mat (Fin d × Fin d)) : Prop :=
  PassiveMemory.DephasingGram C ∧ ∀ E : PassiveMemory.KrausChannel (Fin d),
    PassiveMemory.choi d (PassiveMemory.implemented τ Nen Nde E) =
      Matrix.hadamard C (PassiveMemory.choi d (PassiveMemory.act E))

/-- Section V.C asks whether every passive realization has a classical Gram matrix. -/
def wishpool_target_prop : Prop :=
  ∀ (d r : ℕ), 0 < d → 0 < r →
    ∀ (τ : PassiveMemory.DensityState (Fin r))
      (Nen Nde : PassiveMemory.KrausChannel (Fin d × Fin r))
      (C : PassiveMemory.Mat (Fin d × Fin d)),
      PassiveMemory.Implements τ Nen Nde C →
        PassiveMemory.Passive τ Nen → PassiveMemory.ClassicalGram C
