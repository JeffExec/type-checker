/**
 * Hindley-Milner Type Inference (Algorithm W)
 * 
 * Full implementation with:
 * - Parametric polymorphism
 * - Let-polymorphism
 * - Unification
 * - Occurs check
 */

// ============================================================================
// Types
// ============================================================================

type Type =
    | { tag: 'TVar'; name: string }
    | { tag: 'TInt' }
    | { tag: 'TBool' }
    | { tag: 'TArrow'; param: Type; ret: Type }
    | { tag: 'TPair'; fst: Type; snd: Type };

const TVar = (name: string): Type => ({ tag: 'TVar', name });
const TInt: Type = { tag: 'TInt' };
const TBool: Type = { tag: 'TBool' };
const TArrow = (param: Type, ret: Type): Type => ({ tag: 'TArrow', param, ret });
const TPair = (fst: Type, snd: Type): Type => ({ tag: 'TPair', fst, snd });

// Type schemes: ∀α₁...αₙ. τ
interface Scheme {
    vars: string[];  // Quantified type variables
    type: Type;
}

const mono = (type: Type): Scheme => ({ vars: [], type });
const forall = (vars: string[], type: Type): Scheme => ({ vars, type });

// ============================================================================
// Pretty Printing
// ============================================================================

function typeToString(t: Type): string {
    switch (t.tag) {
        case 'TVar': return t.name;
        case 'TInt': return 'Int';
        case 'TBool': return 'Bool';
        case 'TArrow': {
            const paramStr = t.param.tag === 'TArrow'
                ? `(${typeToString(t.param)})`
                : typeToString(t.param);
            return `${paramStr} → ${typeToString(t.ret)}`;
        }
        case 'TPair':
            return `(${typeToString(t.fst)}, ${typeToString(t.snd)})`;
    }
}

function schemeToString(s: Scheme): string {
    if (s.vars.length === 0) {
        return typeToString(s.type);
    }
    return `∀${s.vars.join(' ')}. ${typeToString(s.type)}`;
}

// ============================================================================
// Expressions
// ============================================================================

type Expr =
    | { tag: 'Var'; name: string }
    | { tag: 'Int'; value: number }
    | { tag: 'Bool'; value: boolean }
    | { tag: 'Lambda'; param: string; body: Expr }
    | { tag: 'App'; fn: Expr; arg: Expr }
    | { tag: 'Let'; name: string; value: Expr; body: Expr }
    | { tag: 'If'; cond: Expr; then: Expr; else_: Expr }
    | { tag: 'BinOp'; op: '+' | '-' | '*' | '==' | '<'; left: Expr; right: Expr }
    | { tag: 'Pair'; fst: Expr; snd: Expr };

const Var = (name: string): Expr => ({ tag: 'Var', name });
const Int = (value: number): Expr => ({ tag: 'Int', value });
const Bool = (value: boolean): Expr => ({ tag: 'Bool', value });
const Lambda = (param: string, body: Expr): Expr => ({ tag: 'Lambda', param, body });
const App = (fn: Expr, arg: Expr): Expr => ({ tag: 'App', fn, arg });
const Let = (name: string, value: Expr, body: Expr): Expr => 
    ({ tag: 'Let', name, value, body });
const If = (cond: Expr, then_: Expr, else_: Expr): Expr =>
    ({ tag: 'If', cond, then: then_, else_: else_ });
const BinOp = (op: '+' | '-' | '*' | '==' | '<', left: Expr, right: Expr): Expr =>
    ({ tag: 'BinOp', op, left, right });
const Pair = (fst: Expr, snd: Expr): Expr => ({ tag: 'Pair', fst, snd });

function exprToString(e: Expr): string {
    switch (e.tag) {
        case 'Var': return e.name;
        case 'Int': return String(e.value);
        case 'Bool': return String(e.value);
        case 'Lambda': return `λ${e.param}. ${exprToString(e.body)}`;
        case 'App': return `(${exprToString(e.fn)} ${exprToString(e.arg)})`;
        case 'Let': return `let ${e.name} = ${exprToString(e.value)} in ${exprToString(e.body)}`;
        case 'If': return `if ${exprToString(e.cond)} then ${exprToString(e.then)} else ${exprToString(e.else_)}`;
        case 'BinOp': return `(${exprToString(e.left)} ${e.op} ${exprToString(e.right)})`;
        case 'Pair': return `(${exprToString(e.fst)}, ${exprToString(e.snd)})`;
    }
}

// ============================================================================
// Substitution
// ============================================================================

type Subst = Map<string, Type>;

const emptySubst: Subst = new Map();

function applySubst(subst: Subst, type: Type): Type {
    switch (type.tag) {
        case 'TVar': {
            const replacement = subst.get(type.name);
            return replacement ? applySubst(subst, replacement) : type;
        }
        case 'TInt':
        case 'TBool':
            return type;
        case 'TArrow':
            return TArrow(
                applySubst(subst, type.param),
                applySubst(subst, type.ret)
            );
        case 'TPair':
            return TPair(
                applySubst(subst, type.fst),
                applySubst(subst, type.snd)
            );
    }
}

function applySubstScheme(subst: Subst, scheme: Scheme): Scheme {
    // Don't substitute bound variables
    const filteredSubst = new Map(subst);
    for (const v of scheme.vars) {
        filteredSubst.delete(v);
    }
    return { vars: scheme.vars, type: applySubst(filteredSubst, scheme.type) };
}

function composeSubst(s1: Subst, s2: Subst): Subst {
    // Apply s1 to all types in s2, then add s1's mappings
    const result = new Map<string, Type>();
    for (const [k, v] of s2) {
        result.set(k, applySubst(s1, v));
    }
    for (const [k, v] of s1) {
        if (!result.has(k)) {
            result.set(k, v);
        }
    }
    return result;
}

// ============================================================================
// Free Type Variables
// ============================================================================

function freeVars(type: Type): Set<string> {
    switch (type.tag) {
        case 'TVar': return new Set([type.name]);
        case 'TInt':
        case 'TBool': return new Set();
        case 'TArrow': {
            const paramFV = freeVars(type.param);
            const retFV = freeVars(type.ret);
            return new Set([...paramFV, ...retFV]);
        }
        case 'TPair': {
            const fstFV = freeVars(type.fst);
            const sndFV = freeVars(type.snd);
            return new Set([...fstFV, ...sndFV]);
        }
    }
}

function freeVarsScheme(scheme: Scheme): Set<string> {
    const typeFV = freeVars(scheme.type);
    for (const v of scheme.vars) {
        typeFV.delete(v);
    }
    return typeFV;
}

// ============================================================================
// Type Environment
// ============================================================================

type TypeEnv = Map<string, Scheme>;

function freeVarsEnv(env: TypeEnv): Set<string> {
    const result = new Set<string>();
    for (const scheme of env.values()) {
        for (const v of freeVarsScheme(scheme)) {
            result.add(v);
        }
    }
    return result;
}

function applySubstEnv(subst: Subst, env: TypeEnv): TypeEnv {
    const result = new Map<string, Scheme>();
    for (const [k, v] of env) {
        result.set(k, applySubstScheme(subst, v));
    }
    return result;
}

// ============================================================================
// Fresh Type Variables
// ============================================================================

let typeVarCounter = 0;

function freshTVar(): Type {
    return TVar(`t${typeVarCounter++}`);
}

function resetTypeVars(): void {
    typeVarCounter = 0;
}

// ============================================================================
// Instantiation and Generalization
// ============================================================================

function instantiate(scheme: Scheme): Type {
    // Replace all quantified variables with fresh ones
    const subst: Subst = new Map();
    for (const v of scheme.vars) {
        subst.set(v, freshTVar());
    }
    return applySubst(subst, scheme.type);
}

function generalize(env: TypeEnv, type: Type): Scheme {
    // Quantify over variables free in type but not in env
    const envFV = freeVarsEnv(env);
    const typeFV = freeVars(type);
    const vars: string[] = [];
    for (const v of typeFV) {
        if (!envFV.has(v)) {
            vars.push(v);
        }
    }
    vars.sort(); // Deterministic ordering
    return { vars, type };
}

// ============================================================================
// Unification
// ============================================================================

class TypeError extends Error {
    constructor(message: string) {
        super(message);
        this.name = 'TypeError';
    }
}

function occursIn(varName: string, type: Type): boolean {
    switch (type.tag) {
        case 'TVar': return type.name === varName;
        case 'TInt':
        case 'TBool': return false;
        case 'TArrow': return occursIn(varName, type.param) || occursIn(varName, type.ret);
        case 'TPair': return occursIn(varName, type.fst) || occursIn(varName, type.snd);
    }
}

function unify(t1: Type, t2: Type): Subst {
    // Apply any existing knowledge
    t1 = t1;
    t2 = t2;

    if (t1.tag === 'TVar') {
        if (t2.tag === 'TVar' && t1.name === t2.name) {
            return emptySubst;
        }
        if (occursIn(t1.name, t2)) {
            throw new TypeError(`Occurs check failed: ${t1.name} in ${typeToString(t2)}`);
        }
        return new Map([[t1.name, t2]]);
    }

    if (t2.tag === 'TVar') {
        return unify(t2, t1);
    }

    if (t1.tag === 'TInt' && t2.tag === 'TInt') {
        return emptySubst;
    }

    if (t1.tag === 'TBool' && t2.tag === 'TBool') {
        return emptySubst;
    }

    if (t1.tag === 'TArrow' && t2.tag === 'TArrow') {
        const s1 = unify(t1.param, t2.param);
        const s2 = unify(applySubst(s1, t1.ret), applySubst(s1, t2.ret));
        return composeSubst(s2, s1);
    }

    if (t1.tag === 'TPair' && t2.tag === 'TPair') {
        const s1 = unify(t1.fst, t2.fst);
        const s2 = unify(applySubst(s1, t1.snd), applySubst(s1, t2.snd));
        return composeSubst(s2, s1);
    }

    throw new TypeError(`Cannot unify ${typeToString(t1)} with ${typeToString(t2)}`);
}

// ============================================================================
// Algorithm W
// ============================================================================

function infer(env: TypeEnv, expr: Expr): [Subst, Type] {
    switch (expr.tag) {
        case 'Var': {
            const scheme = env.get(expr.name);
            if (!scheme) {
                throw new TypeError(`Unbound variable: ${expr.name}`);
            }
            return [emptySubst, instantiate(scheme)];
        }

        case 'Int':
            return [emptySubst, TInt];

        case 'Bool':
            return [emptySubst, TBool];

        case 'Lambda': {
            // Create fresh type variable for parameter
            const paramType = freshTVar();
            // Extend environment with parameter
            const newEnv = new Map(env);
            newEnv.set(expr.param, mono(paramType));
            // Infer body type
            const [s1, bodyType] = infer(newEnv, expr.body);
            // Construct arrow type
            return [s1, TArrow(applySubst(s1, paramType), bodyType)];
        }

        case 'App': {
            // Infer function type
            const [s1, fnType] = infer(env, expr.fn);
            // Infer argument type (with updated env)
            const [s2, argType] = infer(applySubstEnv(s1, env), expr.arg);
            // Create fresh type variable for result
            const retType = freshTVar();
            // Unify function type with arg → ret
            const s3 = unify(
                applySubst(s2, fnType),
                TArrow(argType, retType)
            );
            return [composeSubst(s3, composeSubst(s2, s1)), applySubst(s3, retType)];
        }

        case 'Let': {
            // Infer value type
            const [s1, valType] = infer(env, expr.value);
            // Generalize (this is where polymorphism happens!)
            const env1 = applySubstEnv(s1, env);
            const scheme = generalize(env1, valType);
            // Extend environment with generalized scheme
            const newEnv = new Map(env1);
            newEnv.set(expr.name, scheme);
            // Infer body type
            const [s2, bodyType] = infer(newEnv, expr.body);
            return [composeSubst(s2, s1), bodyType];
        }

        case 'If': {
            // Infer condition type
            const [s1, condType] = infer(env, expr.cond);
            // Condition must be Bool
            const s2 = unify(condType, TBool);
            const s12 = composeSubst(s2, s1);
            // Infer branch types
            const [s3, thenType] = infer(applySubstEnv(s12, env), expr.then);
            const [s4, elseType] = infer(applySubstEnv(composeSubst(s3, s12), env), expr.else_);
            // Branches must have same type
            const s5 = unify(applySubst(s4, thenType), elseType);
            return [
                composeSubst(s5, composeSubst(s4, composeSubst(s3, s12))),
                applySubst(s5, elseType)
            ];
        }

        case 'BinOp': {
            const [s1, leftType] = infer(env, expr.left);
            const [s2, rightType] = infer(applySubstEnv(s1, env), expr.right);
            const s12 = composeSubst(s2, s1);

            switch (expr.op) {
                case '+':
                case '-':
                case '*': {
                    const s3 = unify(applySubst(s12, leftType), TInt);
                    const s4 = unify(applySubst(composeSubst(s3, s12), rightType), TInt);
                    return [composeSubst(s4, composeSubst(s3, s12)), TInt];
                }
                case '==': {
                    const s3 = unify(applySubst(s12, leftType), applySubst(s12, rightType));
                    return [composeSubst(s3, s12), TBool];
                }
                case '<': {
                    const s3 = unify(applySubst(s12, leftType), TInt);
                    const s4 = unify(applySubst(composeSubst(s3, s12), rightType), TInt);
                    return [composeSubst(s4, composeSubst(s3, s12)), TBool];
                }
            }
        }

        case 'Pair': {
            const [s1, fstType] = infer(env, expr.fst);
            const [s2, sndType] = infer(applySubstEnv(s1, env), expr.snd);
            return [composeSubst(s2, s1), TPair(applySubst(s2, fstType), sndType)];
        }
    }
}

// ============================================================================
// Main Interface
// ============================================================================

function inferType(expr: Expr): Scheme {
    resetTypeVars();
    const [subst, type] = infer(new Map(), expr);
    const finalType = applySubst(subst, type);
    return generalize(new Map(), finalType);
}

// ============================================================================
// Demo
// ============================================================================

function demo() {
    console.log('=== Hindley-Milner Type Inference (Algorithm W) ===\n');

    const examples: [string, Expr][] = [
        // Basic literals
        ['42', Int(42)],
        ['true', Bool(true)],

        // Identity function (polymorphic!)
        ['λx. x', Lambda('x', Var('x'))],

        // Constant function
        ['λx. λy. x', Lambda('x', Lambda('y', Var('x')))],

        // Application
        ['(λx. x) 5', App(Lambda('x', Var('x')), Int(5))],

        // Arithmetic
        ['λx. x + 1', Lambda('x', BinOp('+', Var('x'), Int(1)))],

        // Higher-order
        ['λf. λx. f x', Lambda('f', Lambda('x', App(Var('f'), Var('x'))))],

        // Let polymorphism - the key feature!
        ['let id = λx. x in id', Let('id', Lambda('x', Var('x')), Var('id'))],

        // Polymorphic use of id
        ['let id = λx. x in (id 1, id true)',
         Let('id', Lambda('x', Var('x')), 
             Pair(App(Var('id'), Int(1)), App(Var('id'), Bool(true))))],

        // Composition
        ['λf. λg. λx. f (g x)',
         Lambda('f', Lambda('g', Lambda('x', 
             App(Var('f'), App(Var('g'), Var('x'))))))],

        // S combinator
        ['λf. λg. λx. f x (g x)',
         Lambda('f', Lambda('g', Lambda('x',
             App(App(Var('f'), Var('x')), App(Var('g'), Var('x'))))))],

        // Let with arithmetic
        ['let double = λx. x + x in double 5',
         Let('double', Lambda('x', BinOp('+', Var('x'), Var('x'))),
             App(Var('double'), Int(5)))],

        // Conditional
        ['λx. if x then 1 else 0',
         Lambda('x', If(Var('x'), Int(1), Int(0)))],

        // Nested let
        ['let id = λx. x in let f = λy. id y in f 5',
         Let('id', Lambda('x', Var('x')),
             Let('f', Lambda('y', App(Var('id'), Var('y'))),
                 App(Var('f'), Int(5))))],

        // Pairs
        ['λx. λy. (x, y)',
         Lambda('x', Lambda('y', Pair(Var('x'), Var('y'))))],

        // Const (K combinator)
        ['let const = λx. λy. x in const true 5',
         Let('const', Lambda('x', Lambda('y', Var('x'))),
             App(App(Var('const'), Bool(true)), Int(5)))],
    ];

    for (const [name, expr] of examples) {
        try {
            const scheme = inferType(expr);
            console.log(`✓ ${name}`);
            console.log(`  : ${schemeToString(scheme)}\n`);
        } catch (e) {
            if (e instanceof TypeError) {
                console.log(`✗ ${name}`);
                console.log(`  Error: ${e.message}\n`);
            } else {
                throw e;
            }
        }
    }

    // Error cases
    console.log('--- Error Cases ---\n');

    const errorCases: [string, Expr][] = [
        // Unbound variable
        ['x', Var('x')],

        // Infinite type (occurs check)
        ['λx. x x', Lambda('x', App(Var('x'), Var('x')))],

        // Type mismatch
        ['1 + true', BinOp('+', Int(1), Bool(true))],

        // Condition not bool
        ['if 1 then 2 else 3', If(Int(1), Int(2), Int(3))],

        // Branch type mismatch
        ['if true then 1 else false', If(Bool(true), Int(1), Bool(false))],
    ];

    for (const [name, expr] of errorCases) {
        try {
            const scheme = inferType(expr);
            console.log(`✗ ${name} should have failed but got: ${schemeToString(scheme)}\n`);
        } catch (e) {
            if (e instanceof TypeError) {
                console.log(`✓ ${name}`);
                console.log(`  Correctly rejected: ${e.message}\n`);
            } else {
                throw e;
            }
        }
    }
}

demo();

export { 
    Type, Scheme, Expr, 
    inferType, 
    TVar, TInt, TBool, TArrow, TPair,
    Var, Int, Bool, Lambda, App, Let, If, BinOp, Pair 
};
