/**
 * Simply Typed Lambda Calculus - Type Checker
 * 
 * A minimal implementation demonstrating type checking for STLC.
 * All lambda parameters have explicit type annotations.
 */

// ============================================================================
// Types
// ============================================================================

type Type = 
    | { tag: 'TInt' }
    | { tag: 'TBool' }
    | { tag: 'TArrow'; param: Type; ret: Type };

const TInt: Type = { tag: 'TInt' };
const TBool: Type = { tag: 'TBool' };
const TArrow = (param: Type, ret: Type): Type => ({ tag: 'TArrow', param, ret });

function typeToString(t: Type): string {
    switch (t.tag) {
        case 'TInt': return 'Int';
        case 'TBool': return 'Bool';
        case 'TArrow': {
            const paramStr = t.param.tag === 'TArrow' 
                ? `(${typeToString(t.param)})` 
                : typeToString(t.param);
            return `${paramStr} → ${typeToString(t.ret)}`;
        }
    }
}

function typesEqual(t1: Type, t2: Type): boolean {
    if (t1.tag !== t2.tag) return false;
    if (t1.tag === 'TArrow' && t2.tag === 'TArrow') {
        return typesEqual(t1.param, t2.param) && typesEqual(t1.ret, t2.ret);
    }
    return true;
}

// ============================================================================
// Expressions
// ============================================================================

type Expr =
    | { tag: 'Var'; name: string }
    | { tag: 'Int'; value: number }
    | { tag: 'Bool'; value: boolean }
    | { tag: 'Lambda'; param: string; paramType: Type; body: Expr }
    | { tag: 'App'; fn: Expr; arg: Expr }
    | { tag: 'If'; cond: Expr; then: Expr; else_: Expr }
    | { tag: 'BinOp'; op: '+' | '-' | '*' | '==' | '<'; left: Expr; right: Expr };

// Constructors for cleaner syntax
const Var = (name: string): Expr => ({ tag: 'Var', name });
const Int = (value: number): Expr => ({ tag: 'Int', value });
const Bool = (value: boolean): Expr => ({ tag: 'Bool', value });
const Lambda = (param: string, paramType: Type, body: Expr): Expr => 
    ({ tag: 'Lambda', param, paramType, body });
const App = (fn: Expr, arg: Expr): Expr => ({ tag: 'App', fn, arg });
const If = (cond: Expr, then_: Expr, else_: Expr): Expr => 
    ({ tag: 'If', cond, then: then_, else_: else_ });
const BinOp = (op: '+' | '-' | '*' | '==' | '<', left: Expr, right: Expr): Expr =>
    ({ tag: 'BinOp', op, left, right });

function exprToString(e: Expr): string {
    switch (e.tag) {
        case 'Var': return e.name;
        case 'Int': return String(e.value);
        case 'Bool': return String(e.value);
        case 'Lambda': return `λ${e.param}:${typeToString(e.paramType)}. ${exprToString(e.body)}`;
        case 'App': return `(${exprToString(e.fn)} ${exprToString(e.arg)})`;
        case 'If': return `if ${exprToString(e.cond)} then ${exprToString(e.then)} else ${exprToString(e.else_)}`;
        case 'BinOp': return `(${exprToString(e.left)} ${e.op} ${exprToString(e.right)})`;
    }
}

// ============================================================================
// Type Environment (Context)
// ============================================================================

type Context = Map<string, Type>;

function extendContext(ctx: Context, name: string, type: Type): Context {
    const newCtx = new Map(ctx);
    newCtx.set(name, type);
    return newCtx;
}

// ============================================================================
// Type Checker
// ============================================================================

class TypeError extends Error {
    constructor(message: string) {
        super(message);
        this.name = 'TypeError';
    }
}

function typecheck(ctx: Context, expr: Expr): Type {
    switch (expr.tag) {
        case 'Var': {
            const type = ctx.get(expr.name);
            if (!type) {
                throw new TypeError(`Unbound variable: ${expr.name}`);
            }
            return type;
        }

        case 'Int':
            return TInt;

        case 'Bool':
            return TBool;

        case 'Lambda': {
            // Extend context with parameter
            const newCtx = extendContext(ctx, expr.param, expr.paramType);
            // Check body in extended context
            const bodyType = typecheck(newCtx, expr.body);
            // Lambda has arrow type
            return TArrow(expr.paramType, bodyType);
        }

        case 'App': {
            const fnType = typecheck(ctx, expr.fn);
            const argType = typecheck(ctx, expr.arg);

            if (fnType.tag !== 'TArrow') {
                throw new TypeError(
                    `Expected function type, got ${typeToString(fnType)}`
                );
            }

            if (!typesEqual(fnType.param, argType)) {
                throw new TypeError(
                    `Type mismatch: expected ${typeToString(fnType.param)}, ` +
                    `got ${typeToString(argType)}`
                );
            }

            return fnType.ret;
        }

        case 'If': {
            const condType = typecheck(ctx, expr.cond);
            if (!typesEqual(condType, TBool)) {
                throw new TypeError(
                    `Condition must be Bool, got ${typeToString(condType)}`
                );
            }

            const thenType = typecheck(ctx, expr.then);
            const elseType = typecheck(ctx, expr.else_);

            if (!typesEqual(thenType, elseType)) {
                throw new TypeError(
                    `Branch types don't match: ${typeToString(thenType)} vs ${typeToString(elseType)}`
                );
            }

            return thenType;
        }

        case 'BinOp': {
            const leftType = typecheck(ctx, expr.left);
            const rightType = typecheck(ctx, expr.right);

            switch (expr.op) {
                case '+':
                case '-':
                case '*': {
                    if (!typesEqual(leftType, TInt) || !typesEqual(rightType, TInt)) {
                        throw new TypeError(
                            `Arithmetic operator requires Int operands, ` +
                            `got ${typeToString(leftType)} and ${typeToString(rightType)}`
                        );
                    }
                    return TInt;
                }

                case '==': {
                    if (!typesEqual(leftType, rightType)) {
                        throw new TypeError(
                            `Cannot compare ${typeToString(leftType)} with ${typeToString(rightType)}`
                        );
                    }
                    return TBool;
                }

                case '<': {
                    if (!typesEqual(leftType, TInt) || !typesEqual(rightType, TInt)) {
                        throw new TypeError(
                            `Comparison requires Int operands, ` +
                            `got ${typeToString(leftType)} and ${typeToString(rightType)}`
                        );
                    }
                    return TBool;
                }
            }
        }
    }
}

// ============================================================================
// Demo
// ============================================================================

function demo() {
    console.log('=== Simply Typed Lambda Calculus Type Checker ===\n');

    const examples: [string, Expr][] = [
        // Basic literals
        ['42', Int(42)],
        ['true', Bool(true)],
        
        // Identity function
        ['λx:Int. x', Lambda('x', TInt, Var('x'))],
        
        // Constant function
        ['λx:Int. λy:Bool. x', Lambda('x', TInt, Lambda('y', TBool, Var('x')))],
        
        // Application
        ['(λx:Int. x) 5', App(Lambda('x', TInt, Var('x')), Int(5))],
        
        // Arithmetic
        ['1 + 2', BinOp('+', Int(1), Int(2))],
        
        // Higher-order function
        ['λf:Int→Int. λx:Int. f x', 
         Lambda('f', TArrow(TInt, TInt), Lambda('x', TInt, App(Var('f'), Var('x'))))],
        
        // Conditional
        ['if true then 1 else 2', If(Bool(true), Int(1), Int(2))],
        
        // Comparison
        ['1 < 2', BinOp('<', Int(1), Int(2))],
        
        // Composition
        ['λf:Int→Int. λg:Int→Int. λx:Int. f (g x)',
         Lambda('f', TArrow(TInt, TInt),
             Lambda('g', TArrow(TInt, TInt),
                 Lambda('x', TInt,
                     App(Var('f'), App(Var('g'), Var('x'))))))],
    ];

    const emptyCtx: Context = new Map();

    for (const [name, expr] of examples) {
        try {
            const type = typecheck(emptyCtx, expr);
            console.log(`✓ ${name}`);
            console.log(`  : ${typeToString(type)}\n`);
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
        
        // Type mismatch in application
        ['(λx:Int. x) true', App(Lambda('x', TInt, Var('x')), Bool(true))],
        
        // Not a function
        ['1 2', App(Int(1), Int(2))],
        
        // Branch type mismatch
        ['if true then 1 else false', If(Bool(true), Int(1), Bool(false))],
        
        // Arithmetic on wrong type
        ['true + 1', BinOp('+', Bool(true), Int(1))],
    ];

    for (const [name, expr] of errorCases) {
        try {
            const type = typecheck(emptyCtx, expr);
            console.log(`✗ ${name} should have failed but got: ${typeToString(type)}\n`);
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

export { Type, Expr, typecheck, TInt, TBool, TArrow, Var, Int, Bool, Lambda, App, If, BinOp };
