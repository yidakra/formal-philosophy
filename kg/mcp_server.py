"""Minimal MCP server (stdio, JSON-RPC 2.0) exposing the knowledge-graph queries to agents.

Usage, in an MCP client configuration:
  {"mcpServers": {"philosophy-kg": {"command": "python3", "args": ["kg/mcp_server.py"]}}}

Tools: kg_search, kg_node, kg_neighbors, kg_claim_status, kg_compare_theories,
kg_assumptions, kg_countermodels, kg_objections, kg_context. All are read-only. Each result
keeps the `basis` of every relation (machine, textual, registry, heuristic, curated).
Optional `holdout` (list of node-id regexes) hides nodes, as in the benchmark.
Standard library only; no network access.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from query import KG, Holdout  # noqa: E402

PROTOCOL = '2024-11-05'
STR = {'type': 'string'}
HOLD = {'type': 'array', 'items': STR, 'description': 'node-id regexes to hide'}
TOOLS = {
    'kg_search': ('Search nodes by words in names, labels, summaries and statements.',
                  {'query': STR, 'kind': STR, 'limit': {'type': 'integer'}, 'holdout': HOLD}, ['query']),
    'kg_node': ('One node with the types of its incoming and outgoing edges.', {'id': STR}, ['id']),
    'kg_neighbors': ('Edges of a node, optionally filtered by edge type, basis and direction.',
                     {'id': STR, 'type': STR, 'basis': STR, 'direction': STR, 'holdout': HOLD}, ['id']),
    'kg_claim_status': ('Every statement with this name across theories: status in the source, '
                        'logic, quantification and local evidence.', {'name': STR, 'holdout': HOLD}, ['name']),
    'kg_compare_theories': ('Declarations two modules share and whether statements and definitions differ.',
                            {'a': STR, 'b': STR}, ['a', 'b']),
    'kg_assumptions': ('Postulates and hypotheses a result uses (machine-derived; sufficient, not necessary).',
                       {'decl': STR, 'holdout': HOLD}, ['decl']),
    'kg_countermodels': ('Refuted statements and checked countermodels for a claim name.',
                         {'name': STR, 'holdout': HOLD}, ['name']),
    'kg_objections': ('Curated objections against a node, its theory or its concepts, with replies.',
                      {'target': STR, 'holdout': HOLD}, ['target']),
    'kg_context': ('Graph-assisted retrieval: a text context for a question, within a character budget.',
                   {'query': STR, 'budget': {'type': 'integer'}, 'strategy': {'type': 'string', 'enum': ['bfs', 'dfs']},
                    'holdout': HOLD}, ['query']),
}


def call(kg, name, a):
    h = Holdout(a.get('holdout', []))
    if name == 'kg_search':
        return kg.search(a['query'], kind=a.get('kind'), limit=a.get('limit', 20), holdout=h)
    if name == 'kg_node':
        return kg.node(a['id'])
    if name == 'kg_neighbors':
        return kg.neighbors(a['id'], a.get('type'), a.get('basis'), a.get('direction', 'both'), h)
    if name == 'kg_claim_status':
        return kg.claim_status(a['name'], h)
    if name == 'kg_compare_theories':
        return kg.compare_theories(a['a'], a['b'])
    if name == 'kg_assumptions':
        return kg.assumptions(a['decl'], h)
    if name == 'kg_countermodels':
        return kg.countermodels(a['name'], h)
    if name == 'kg_objections':
        return kg.objections(a['target'], h)
    if name == 'kg_context':
        return kg.context(a['query'], a.get('budget', 8000), h, strategy=a.get('strategy', 'bfs'))
    raise KeyError(name)


def handle(kg, msg):
    mid, method, params = msg.get('id'), msg.get('method'), msg.get('params') or {}
    if method == 'initialize':
        result = {'protocolVersion': PROTOCOL, 'capabilities': {'tools': {}},
                  'serverInfo': {'name': 'philosophy-kg', 'version': '0.1.0'}}
    elif method == 'tools/list':
        result = {'tools': [{'name': n, 'description': d,
                             'inputSchema': {'type': 'object', 'properties': p, 'required': r}}
                            for n, (d, p, r) in TOOLS.items()]}
    elif method == 'tools/call':
        try:
            out = call(kg, params['name'], params.get('arguments') or {})
            text = out if isinstance(out, str) else json.dumps(out, ensure_ascii=False, indent=1)
            result = {'content': [{'type': 'text', 'text': text}], 'isError': False}
        except Exception as e:  # reported to the client as a tool error
            result = {'content': [{'type': 'text', 'text': f'error: {e!r}'}], 'isError': True}
    elif method == 'ping':
        result = {}
    elif mid is None:
        return None  # notification
    else:
        return {'jsonrpc': '2.0', 'id': mid, 'error': {'code': -32601, 'message': f'unknown method {method}'}}
    return {'jsonrpc': '2.0', 'id': mid, 'result': result}


def main():
    kg = KG()
    for line in sys.stdin:
        if not line.strip():
            continue
        try:
            resp = handle(kg, json.loads(line))
        except json.JSONDecodeError:
            resp = {'jsonrpc': '2.0', 'id': None, 'error': {'code': -32700, 'message': 'parse error'}}
        if resp is not None:
            sys.stdout.write(json.dumps(resp, ensure_ascii=False) + '\n')
            sys.stdout.flush()


if __name__ == '__main__':
    main()
