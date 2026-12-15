import Mathlib

abbrev FrasserFlag {v : ℕ} (I : Fin v → Fin v → Prop) :=
  {f : Fin v × Fin v // I f.1 f.2}

abbrev FrasserExpandedFlagVertex {v : ℕ} (I : Fin v → Fin v → Prop) (K : ℕ) :=
  (Fin v × Fin K) ⊕ FrasserFlag I

abbrev frasserExpandedFlagAdj {v : ℕ} {I : Fin v → Fin v → Prop} {K : ℕ} :
    FrasserExpandedFlagVertex I K → FrasserExpandedFlagVertex I K → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x ≠ y
  | .inl x, .inr f => x.1 = f.val.1
  | .inr f, .inl x => x.1 = f.val.1
  | .inr f, .inr g => f.val.2 = g.val.2 ∧ f ≠ g

abbrev frasserExpandedFlagGraph {v : ℕ} (I : Fin v → Fin v → Prop) (K : ℕ) :
    SimpleGraph (FrasserExpandedFlagVertex I K) where
  Adj := frasserExpandedFlagAdj
  symm := ⟨by
    rintro (x | f) (y | g) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | f) h <;> exact h.2 rfl⟩

def frasserProjectivePlane {v : ℕ} (I : Fin v → Fin v → Prop) (k : ℕ) : Prop :=
  3 ≤ k ∧
  v = k * (k - 1) + 1 ∧
  (∀ p : Fin v, Nat.card {b : Fin v // I p b} = k) ∧
  (∀ b : Fin v, Nat.card {p : Fin v // I p b} = k) ∧
  (∀ p q : Fin v, p ≠ q → ∃! b : Fin v, I p b ∧ I q b) ∧
  (∀ b c : Fin v, b ≠ c → ∃! p : Fin v, I p b ∧ I p c)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    (∃ d : ℕ, ∀ x : Fin n, Nat.card (G.neighborSet x) = d) →
    (∀ x y : Fin n, x ≠ y →
      ∃ f : {w : G.Walk x y // w.length = G.dist x y} → Fin 3, Function.Injective f) →
    ∃ v k K : ℕ, ∃ I : Fin v → Fin v → Prop,
      frasserProjectivePlane I k ∧ 0 < K ∧
      Nonempty (G ≃g frasserExpandedFlagGraph I K)
